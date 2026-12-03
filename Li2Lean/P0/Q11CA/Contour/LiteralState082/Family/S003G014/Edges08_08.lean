/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G014.Coordinates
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
def q11EdgeS003G014082P08U : Rat := ((227336390183747717039 : Rat) / 202816461802779805000)
def q11EdgeS003G014082P08LogArgument : Rat := ((54635795769768700438638721937044410927521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082P08AtanArgument : Rat := ((227336390183747717039 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082P08U_exact : q11EdgeS003G014082X - pinnedEdge 8 = q11EdgeS003G014082P08U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 32 - (40 : Int) * 202816461802779805000) * (202816461802779805000 : Int) = (227336390183747717039 : Int) * 202816461802779805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G014082X - pinnedEdge 8) = N3.frac (227336390183747717039) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082P08U = N3.frac (227336390183747717039) (202816461802779805000) := rfl
  have hInt9 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227336390183747717039 : Int) * 202816461802779805000 = (227336390183747717039 : Int) * 202816461802779805000 := rfl
  have hBridge12 : (q11EdgeS003G014082X - pinnedEdge 8) = q11EdgeS003G014082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082P08LogArgument_exact : q11EdgeS003G014082P08U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082P08LogArgument := by
  have hBridge1 : q11EdgeS003G014082P08U = N3.frac (227336390183747717039) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227336390183747717039 : Int) * (227336390183747717039 : Int) * (41134517178198439669195625315838025000000 : Int) = (51681834301777185358538721937044410927521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082P08U * q11EdgeS003G014082P08U) = N3.frac (51681834301777185358538721937044410927521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08U ^ 2) = (q11EdgeS003G014082P08U * q11EdgeS003G014082P08U) := pow_two q11EdgeS003G014082P08U
  have hBridge8 : (q11EdgeS003G014082P08U ^ 2) = N3.frac (51681834301777185358538721937044410927521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt10 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10870071698000000 : Int) * (10870071698000000 : Int) * (1645380687127937586767825012633521 : Int) = (118158458719660603204000000000000 : Int) * 40563292360555961 * 40563292360555961 := rfl
  have hBridge14 : (q11EdgeS003G014082Y * q11EdgeS003G014082Y) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G014082Y ^ 2) = (q11EdgeS003G014082Y * q11EdgeS003G014082Y) := pow_two q11EdgeS003G014082Y
  have hBridge16 : (q11EdgeS003G014082Y ^ 2) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := hBridge15.trans hBridge14
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((51681834301777185358538721937044410927521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (54635795769768700438638721937044410927521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082P08U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (54635795769768700438638721937044410927521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082P08LogArgument = N3.frac (54635795769768700438638721937044410927521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54635795769768700438638721937044410927521 : Int) * 41134517178198439669195625315838025000000 = (54635795769768700438638721937044410927521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082P08U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082P08AtanArgument_exact : q11EdgeS003G014082P08U / q11EdgeS003G014082Y = q11EdgeS003G014082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G014082P08U = N3.frac (227336390183747717039) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227336390183747717039 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (227336390183747717039 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082P08U / q11EdgeS003G014082Y) = N3.frac (227336390183747717039) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082P08AtanArgument = N3.frac (227336390183747717039) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227336390183747717039 : Int) * 54350358490000000000 = (227336390183747717039 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082P08U / q11EdgeS003G014082Y) = q11EdgeS003G014082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082P08LogK : Int := 0
def q11EdgeS003G014082P08LogDown : Rat := ((730198102015 : Rat) / 549755813888)
def q11EdgeS003G014082P08LogUp : Rat := ((1460396204031 : Rat) / 1099511627776)
def q11EdgeS003G014082P08LogY : Rat := ((180442288127 : Rat) / 1279953915903)
theorem q11EdgeS003G014082P08LogK_exact : logRed q11EdgeS003G014082P08LogArgument = q11EdgeS003G014082P08LogK := by
  have hBridge1 : q11EdgeS003G014082P08LogArgument = N3.frac (54635795769768700438638721937044410927521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (229755496175191093866669664329730374881 : Int) * 54635795769768700438638721937044410927521 + (-305166444804236551415589369518451963690 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082P08LogArgument.num = (54635795769768700438638721937044410927521 : Int) ∧ q11EdgeS003G014082P08LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (229755496175191093866669664329730374881) (-305166444804236551415589369518451963690) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 54635795769768700438638721937044410927521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54635795769768700438638721937044410927521 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54635795769768700438638721937044410927521 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 41134517178198439669195625315838025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (41134517178198439669195625315838025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 41134517178198439669195625315838025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82269034356396879338391250631676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54635795769768700438638721937044410927521 : Int) * 1 * (82269034356396879338391250631676050000000 : Int) = (54635795769768700438638721937044410927521 : Int) * 41134517178198439669195625315838025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082P08LogArgument / pow2z (1 : Int)) = N3.frac (54635795769768700438638721937044410927521) (82269034356396879338391250631676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (82269034356396879338391250631676050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82269034356396879338391250631676049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54635795769768700438638721937044410927521 : Int) * 3 ≤ (4 : Int) * 82269034356396879338391250631676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165168750116281416037648836715570967217437 rfl
  have hBridge42 : (q11EdgeS003G014082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (82269034356396879338391250631676050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82269034356396879338391250631676049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (54635795769768700438638721937044410927521 : Int) * 3 < (2 : Int) * 82269034356396879338391250631676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630681403487657360866335452218867217436 rfl
  have hBridge46 : (q11EdgeS003G014082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G014082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54635795769768700438638721937044410927521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G014082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS003G014082P08LogDown_exact : rdn (q11EdgeS003G014082P08LogArgument / pow2z q11EdgeS003G014082P08LogK) = q11EdgeS003G014082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P08LogArgument = N3.frac (54635795769768700438638721937044410927521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54635795769768700438638721937044410927521 : Int) * 1 * (41134517178198439669195625315838025000000 : Int) = (54635795769768700438638721937044410927521 : Int) * 41134517178198439669195625315838025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P08LogArgument / pow2z q11EdgeS003G014082P08LogK) = N3.frac (54635795769768700438638721937044410927521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41134517178198439669195625315838025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1460396204030 : Int) * 41134517178198439669195625315838025000000 ≤ (54635795769768700438638721937044410927521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7650383341526227851918504989415916423296 rfl
  have hInt18 : (54635795769768700438638721937044410927521 : Int) * 1099511627776 < ((1460396204030 : Int)+1) * 41134517178198439669195625315838025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33484133836672211817277120326422108576703 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082P08LogArgument / pow2z q11EdgeS003G014082P08LogK)) = N3.frac (1460396204030) 1099511627776 := root129_rdn_cert (1460396204030 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P08LogDown = N3.frac (730198102015) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1460396204030 : Int) * 549755813888 = (730198102015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082P08LogArgument / pow2z q11EdgeS003G014082P08LogK)) = q11EdgeS003G014082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P08LogUp_exact : rup (q11EdgeS003G014082P08LogArgument / pow2z q11EdgeS003G014082P08LogK) = q11EdgeS003G014082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P08LogArgument = N3.frac (54635795769768700438638721937044410927521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54635795769768700438638721937044410927521 : Int) * 1 * (41134517178198439669195625315838025000000 : Int) = (54635795769768700438638721937044410927521 : Int) * 41134517178198439669195625315838025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P08LogArgument / pow2z q11EdgeS003G014082P08LogK) = N3.frac (54635795769768700438638721937044410927521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41134517178198439669195625315838025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1460396204031 : Int)-1) * 41134517178198439669195625315838025000000 < (54635795769768700438638721937044410927521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7650383341526227851918504989415916423295 rfl
  have hInt18 : (54635795769768700438638721937044410927521 : Int) * 1099511627776 ≤ (1460396204031 : Int) * 41134517178198439669195625315838025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33484133836672211817277120326422108576704 rfl
  have hBridge19 : (rup (q11EdgeS003G014082P08LogArgument / pow2z q11EdgeS003G014082P08LogK)) = N3.frac (1460396204031) 1099511627776 := root129_rup_cert (1460396204031 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P08LogUp = N3.frac (1460396204031) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1460396204031 : Int) * 1099511627776 = (1460396204031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082P08LogArgument / pow2z q11EdgeS003G014082P08LogK)) = q11EdgeS003G014082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P08LogY_exact : logCoordinate q11EdgeS003G014082P08LogDown = q11EdgeS003G014082P08LogY := by
  have hBridge1 : q11EdgeS003G014082P08LogDown = N3.frac (730198102015) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((730198102015 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (180442288127 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082P08LogDown - (1 : Rat)) = N3.frac (180442288127) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((730198102015 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1279953915903 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082P08LogDown + (1 : Rat)) = N3.frac (1279953915903) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180442288127 : Int) * 549755813888 * (1279953915903 : Int) = (180442288127 : Int) * 549755813888 * (1279953915903 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082P08LogDown - (1 : Rat)) / (q11EdgeS003G014082P08LogDown + (1 : Rat))) = N3.frac (180442288127) (1279953915903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082P08LogDown = ((q11EdgeS003G014082P08LogDown - (1 : Rat)) / (q11EdgeS003G014082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082P08LogDown = N3.frac (180442288127) (1279953915903) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt23 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180442288127 : Int) * 1279953915903 = (180442288127 : Int) * 1279953915903 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082P08LogDown = q11EdgeS003G014082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082P08LogH0 : Rat := ((4574105962805060027374102281611091677507954678593987844939012624391647122009868853807712730441849387031758741148350081536268 : Rat) / 4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865)
def q11EdgeS003G014082P08LogH1 : Rat := ((935655611333679517620421685484471407970346540899002234438855775025908402211497345850452630198554507 : Rat) / 2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985)
def q11EdgeS003G014082P08LogH2 : Rat := ((343458300493478435244518419234595913816835547124177825201179471239205676128 : Rat) / 1692882165629892160789909174961385606903689162259204638811978943806910177665)
def q11EdgeS003G014082P08LogH3 : Rat := ((29987435069683238889956879686567098387078119360311 : Rat) / 206665535957802838160122124104332938347114204610637)
def q11EdgeS003G014082P08LogH4 : Rat := ((2034904118810025502874740 : Rat) / 18021102295189663959359499)
def q11EdgeS003G014082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P08LogP1 : Rat := ((32559419344507285168129 : Rat) / 1638282026835423996305409)
def q11EdgeS003G014082P08LogP2 : Rat := ((1060115788051475211368464648016555667797360641 : Rat) / 2683967999451984911170417196160168030482002657281)
def q11EdgeS003G014082P08LogP3 : Rat := ((34516754496900787080544776504115921243471893175033711467872132210689 : Rat) / 4397096534103616002051712142756845732217374447426505555355789464433532929)
def q11EdgeS003G014082P08LogP4 : Rat := ((1123845484076000312527342614749855209766882466331994565092133439966455300138389085815930881 : Rat) / 7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961)
def q11EdgeS003G014082P08LogP5 : Rat := ((36591756394461278687193315870356264981315977480229372103593084712357744556905877882764561814563715170114728091649 : Rat) / 11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049)
def q11EdgeS003G014082P08LogP6 : Rat := ((1191406340999320707041476674419993155844667917594223946306434789089226744357642087174931471012576131921763696097391173134447282285854721 : Rat) / 19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041)
theorem q11EdgeS003G014082P08LogH6_exact : hsum (q11EdgeS003G014082P08LogY ^ 2) 6 0 = q11EdgeS003G014082P08LogH6 := by
  have hBridge1 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt2 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge6 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge8 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082P08LogH5_exact : hsum (q11EdgeS003G014082P08LogY ^ 2) 5 1 = q11EdgeS003G014082P08LogH5 := by
  have hBridge1 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt2 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge6 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge8 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32559419344507285168129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1638282026835423996305409 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH6)) = q11EdgeS003G014082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 5 0 q11EdgeS003G014082P08LogH6 q11EdgeS003G014082P08LogH5 q11EdgeS003G014082P08LogH6_exact hBridge32
theorem q11EdgeS003G014082P08LogH4_exact : hsum (q11EdgeS003G014082P08LogY ^ 2) 4 2 = q11EdgeS003G014082P08LogH4 := by
  have hBridge1 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt2 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge6 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge8 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P08LogH4 = N3.frac (2034904118810025502874740) (18021102295189663959359499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18021102295189663959359499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32559419344507285168129 : Int) * (1 : Int) * (18021102295189663959359499 : Int) = (32559419344507285168129 : Int) * 1638282026835423996305409 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH5) = N3.frac (32559419344507285168129) (18021102295189663959359499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18021102295189663959359499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18021102295189663959359499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18021102295189663959359499 + (32559419344507285168129 : Int) * 9) * (18021102295189663959359499 : Int) = (2034904118810025502874740 : Int) * 9 * 18021102295189663959359499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH5)) = N3.frac (2034904118810025502874740) (18021102295189663959359499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18021102295189663959359499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18021102295189663959359499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2034904118810025502874740 : Int) * 18021102295189663959359499 = (2034904118810025502874740 : Int) * 18021102295189663959359499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH5)) = q11EdgeS003G014082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 4 1 q11EdgeS003G014082P08LogH5 q11EdgeS003G014082P08LogH4 q11EdgeS003G014082P08LogH5_exact hBridge32
theorem q11EdgeS003G014082P08LogH3_exact : hsum (q11EdgeS003G014082P08LogY ^ 2) 3 3 = q11EdgeS003G014082P08LogH3 := by
  have hBridge1 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt2 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge6 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge8 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P08LogH3 = N3.frac (29987435069683238889956879686567098387078119360311) (206665535957802838160122124104332938347114204610637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P08LogH4 = N3.frac (2034904118810025502874740) (18021102295189663959359499) := rfl
  have hInt19 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18021102295189663959359499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29523647993971834022874589157761848335302029230091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32559419344507285168129 : Int) * (2034904118810025502874740 : Int) * (29523647993971834022874589157761848335302029230091 : Int) = (66255296530200695297470075543607150253727161460 : Int) * 1638282026835423996305409 * 18021102295189663959359499 := rfl
  have hBridge23 : ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH4) = N3.frac (66255296530200695297470075543607150253727161460) (29523647993971834022874589157761848335302029230091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29523647993971834022874589157761848335302029230091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (206665535957802838160122124104332938347114204610637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29523647993971834022874589157761848335302029230091 + (66255296530200695297470075543607150253727161460 : Int) * 7) * (206665535957802838160122124104332938347114204610637 : Int) = (29987435069683238889956879686567098387078119360311 : Int) * 7 * 29523647993971834022874589157761848335302029230091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH4)) = N3.frac (29987435069683238889956879686567098387078119360311) (206665535957802838160122124104332938347114204610637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (206665535957802838160122124104332938347114204610637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206665535957802838160122124104332938347114204610637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29987435069683238889956879686567098387078119360311 : Int) * 206665535957802838160122124104332938347114204610637 = (29987435069683238889956879686567098387078119360311 : Int) * 206665535957802838160122124104332938347114204610637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH4)) = q11EdgeS003G014082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 3 2 q11EdgeS003G014082P08LogH4 q11EdgeS003G014082P08LogH3 q11EdgeS003G014082P08LogH4_exact hBridge32
theorem q11EdgeS003G014082P08LogH2_exact : hsum (q11EdgeS003G014082P08LogY ^ 2) 2 4 = q11EdgeS003G014082P08LogH2 := by
  have hBridge1 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt2 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge6 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge8 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P08LogH2 = N3.frac (343458300493478435244518419234595913816835547124177825201179471239205676128) (1692882165629892160789909174961385606903689162259204638811978943806910177665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P08LogH3 = N3.frac (29987435069683238889956879686567098387078119360311) (206665535957802838160122124104332938347114204610637) := rfl
  have hInt19 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (206665535957802838160122124104332938347114204610637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338576433125978432157981834992277121380737832451840927762395788761382035533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32559419344507285168129 : Int) * (29987435069683238889956879686567098387078119360311 : Int) * (338576433125978432157981834992277121380737832451840927762395788761382035533 : Int) = (976373473500000617307316848463758487219542934467379487756736495564728119 : Int) * 1638282026835423996305409 * 206665535957802838160122124104332938347114204610637 := rfl
  have hBridge23 : ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH3) = N3.frac (976373473500000617307316848463758487219542934467379487756736495564728119) (338576433125978432157981834992277121380737832451840927762395788761382035533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338576433125978432157981834992277121380737832451840927762395788761382035533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1692882165629892160789909174961385606903689162259204638811978943806910177665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 338576433125978432157981834992277121380737832451840927762395788761382035533 + (976373473500000617307316848463758487219542934467379487756736495564728119 : Int) * 5) * (1692882165629892160789909174961385606903689162259204638811978943806910177665 : Int) = (343458300493478435244518419234595913816835547124177825201179471239205676128 : Int) * 5 * 338576433125978432157981834992277121380737832451840927762395788761382035533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH3)) = N3.frac (343458300493478435244518419234595913816835547124177825201179471239205676128) (1692882165629892160789909174961385606903689162259204638811978943806910177665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1692882165629892160789909174961385606903689162259204638811978943806910177665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1692882165629892160789909174961385606903689162259204638811978943806910177665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (343458300493478435244518419234595913816835547124177825201179471239205676128 : Int) * 1692882165629892160789909174961385606903689162259204638811978943806910177665 = (343458300493478435244518419234595913816835547124177825201179471239205676128 : Int) * 1692882165629892160789909174961385606903689162259204638811978943806910177665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH3)) = q11EdgeS003G014082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 2 3 q11EdgeS003G014082P08LogH3 q11EdgeS003G014082P08LogH2 q11EdgeS003G014082P08LogH3_exact hBridge32
theorem q11EdgeS003G014082P08LogH1_exact : hsum (q11EdgeS003G014082P08LogY ^ 2) 1 5 = q11EdgeS003G014082P08LogH1 := by
  have hBridge1 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt2 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge6 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge8 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P08LogH1 = N3.frac (935655611333679517620421685484471407970346540899002234438855775025908402211497345850452630198554507) (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P08LogH2 = N3.frac (343458300493478435244518419234595913816835547124177825201179471239205676128) (1692882165629892160789909174961385606903689162259204638811978943806910177665) := rfl
  have hInt19 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1692882165629892160789909174961385606903689162259204638811978943806910177665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32559419344507285168129 : Int) * (343458300493478435244518419234595913816835547124177825201179471239205676128 : Int) * (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 : Int) = (11182802833118957812058359200882255235878291481535728866584765817979558843833285991423003601724512 : Int) * 1638282026835423996305409 * 1692882165629892160789909174961385606903689162259204638811978943806910177665 := rfl
  have hBridge23 : ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH2) = N3.frac (11182802833118957812058359200882255235878291481535728866584765817979558843833285991423003601724512) (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 + (11182802833118957812058359200882255235878291481535728866584765817979558843833285991423003601724512 : Int) * 3) * (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 : Int) = (935655611333679517620421685484471407970346540899002234438855775025908402211497345850452630198554507 : Int) * 3 * 2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH2)) = N3.frac (935655611333679517620421685484471407970346540899002234438855775025908402211497345850452630198554507) (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (935655611333679517620421685484471407970346540899002234438855775025908402211497345850452630198554507 : Int) * 2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 = (935655611333679517620421685484471407970346540899002234438855775025908402211497345850452630198554507 : Int) * 2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH2)) = q11EdgeS003G014082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 1 4 q11EdgeS003G014082P08LogH2 q11EdgeS003G014082P08LogH1 q11EdgeS003G014082P08LogH2_exact hBridge32
theorem q11EdgeS003G014082P08LogH0_exact : hsum (q11EdgeS003G014082P08LogY ^ 2) 0 6 = q11EdgeS003G014082P08LogH0 := by
  have hBridge1 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt2 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge6 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge8 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P08LogH0 = N3.frac (4574105962805060027374102281611091677507954678593987844939012624391647122009868853807712730441849387031758741148350081536268) (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P08LogH1 = N3.frac (935655611333679517620421685484471407970346540899002234438855775025908402211497345850452630198554507) (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985) := rfl
  have hInt19 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32559419344507285168129 : Int) * (935655611333679517620421685484471407970346540899002234438855775025908402211497345850452630198554507 : Int) * (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 : Int) = (30464403411454594738813194567816461605009484579141391097934047629910335757941559604834698685349078299055207393736265707403 : Int) * 1638282026835423996305409 * 2773418425501681679425089978850767458203404748252399516716813027623786530102992179577088879790489985 := rfl
  have hBridge23 : ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH1) = N3.frac (30464403411454594738813194567816461605009484579141391097934047629910335757941559604834698685349078299055207393736265707403) (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 + (30464403411454594738813194567816461605009484579141391097934047629910335757941559604834698685349078299055207393736265707403 : Int) * 1) * (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 : Int) = (4574105962805060027374102281611091677507954678593987844939012624391647122009868853807712730441849387031758741148350081536268 : Int) * 1 * 4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH1)) = N3.frac (4574105962805060027374102281611091677507954678593987844939012624391647122009868853807712730441849387031758741148350081536268) (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4574105962805060027374102281611091677507954678593987844939012624391647122009868853807712730441849387031758741148350081536268 : Int) * 4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 = (4574105962805060027374102281611091677507954678593987844939012624391647122009868853807712730441849387031758741148350081536268 : Int) * 4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P08LogY ^ 2) * q11EdgeS003G014082P08LogH1)) = q11EdgeS003G014082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 0 5 q11EdgeS003G014082P08LogH1 q11EdgeS003G014082P08LogH0 q11EdgeS003G014082P08LogH1_exact hBridge32
theorem q11EdgeS003G014082P08LogP0_exact : (q11EdgeS003G014082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P08LogP0 := by
  have hBridge1 : q11EdgeS003G014082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082P08LogP1_exact : (q11EdgeS003G014082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P08LogP1 := by
  have hBridge1 : q11EdgeS003G014082P08LogP1 = N3.frac (32559419344507285168129) (1638282026835423996305409) := rfl
  have hBridge2 : q11EdgeS003G014082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt4 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge8 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge10 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32559419344507285168129 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1 * 1638282026835423996305409 := rfl
  have hBridge15 : (q11EdgeS003G014082P08LogP0 * (q11EdgeS003G014082P08LogY ^ 2)) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32559419344507285168129 : Int) * 1638282026835423996305409 = (32559419344507285168129 : Int) * 1638282026835423996305409 := rfl
  have hBridge19 : (q11EdgeS003G014082P08LogP0 * (q11EdgeS003G014082P08LogY ^ 2)) = q11EdgeS003G014082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 0 q11EdgeS003G014082P08LogP0 q11EdgeS003G014082P08LogP1 q11EdgeS003G014082P08LogP0_exact hBridge19
theorem q11EdgeS003G014082P08LogP2_exact : (q11EdgeS003G014082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P08LogP2 := by
  have hBridge1 : q11EdgeS003G014082P08LogP2 = N3.frac (1060115788051475211368464648016555667797360641) (2683967999451984911170417196160168030482002657281) := rfl
  have hBridge2 : q11EdgeS003G014082P08LogP1 = N3.frac (32559419344507285168129) (1638282026835423996305409) := rfl
  have hBridge3 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt4 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge8 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge10 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge9.trans hBridge8
  have hInt11 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2683967999451984911170417196160168030482002657281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32559419344507285168129 : Int) * (32559419344507285168129 : Int) * (2683967999451984911170417196160168030482002657281 : Int) = (1060115788051475211368464648016555667797360641 : Int) * 1638282026835423996305409 * 1638282026835423996305409 := rfl
  have hBridge15 : (q11EdgeS003G014082P08LogP1 * (q11EdgeS003G014082P08LogY ^ 2)) = N3.frac (1060115788051475211368464648016555667797360641) (2683967999451984911170417196160168030482002657281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2683967999451984911170417196160168030482002657281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2683967999451984911170417196160168030482002657281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1060115788051475211368464648016555667797360641 : Int) * 2683967999451984911170417196160168030482002657281 = (1060115788051475211368464648016555667797360641 : Int) * 2683967999451984911170417196160168030482002657281 := rfl
  have hBridge19 : (q11EdgeS003G014082P08LogP1 * (q11EdgeS003G014082P08LogY ^ 2)) = q11EdgeS003G014082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 1 q11EdgeS003G014082P08LogP1 q11EdgeS003G014082P08LogP2 q11EdgeS003G014082P08LogP1_exact hBridge19
theorem q11EdgeS003G014082P08LogP3_exact : (q11EdgeS003G014082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P08LogP3 := by
  have hBridge1 : q11EdgeS003G014082P08LogP3 = N3.frac (34516754496900787080544776504115921243471893175033711467872132210689) (4397096534103616002051712142756845732217374447426505555355789464433532929) := rfl
  have hBridge2 : q11EdgeS003G014082P08LogP2 = N3.frac (1060115788051475211368464648016555667797360641) (2683967999451984911170417196160168030482002657281) := rfl
  have hBridge3 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt4 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge8 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge10 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge9.trans hBridge8
  have hInt11 : (2683967999451984911170417196160168030482002657281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4397096534103616002051712142756845732217374447426505555355789464433532929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1060115788051475211368464648016555667797360641 : Int) * (32559419344507285168129 : Int) * (4397096534103616002051712142756845732217374447426505555355789464433532929 : Int) = (34516754496900787080544776504115921243471893175033711467872132210689 : Int) * 2683967999451984911170417196160168030482002657281 * 1638282026835423996305409 := rfl
  have hBridge15 : (q11EdgeS003G014082P08LogP2 * (q11EdgeS003G014082P08LogY ^ 2)) = N3.frac (34516754496900787080544776504115921243471893175033711467872132210689) (4397096534103616002051712142756845732217374447426505555355789464433532929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4397096534103616002051712142756845732217374447426505555355789464433532929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4397096534103616002051712142756845732217374447426505555355789464433532929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34516754496900787080544776504115921243471893175033711467872132210689 : Int) * 4397096534103616002051712142756845732217374447426505555355789464433532929 = (34516754496900787080544776504115921243471893175033711467872132210689 : Int) * 4397096534103616002051712142756845732217374447426505555355789464433532929 := rfl
  have hBridge19 : (q11EdgeS003G014082P08LogP2 * (q11EdgeS003G014082P08LogY ^ 2)) = q11EdgeS003G014082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 2 q11EdgeS003G014082P08LogP2 q11EdgeS003G014082P08LogP3 q11EdgeS003G014082P08LogP2_exact hBridge19
theorem q11EdgeS003G014082P08LogP4_exact : (q11EdgeS003G014082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P08LogP4 := by
  have hBridge1 : q11EdgeS003G014082P08LogP4 = N3.frac (1123845484076000312527342614749855209766882466331994565092133439966455300138389085815930881) (7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961) := rfl
  have hBridge2 : q11EdgeS003G014082P08LogP3 = N3.frac (34516754496900787080544776504115921243471893175033711467872132210689) (4397096534103616002051712142756845732217374447426505555355789464433532929) := rfl
  have hBridge3 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt4 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge8 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge10 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge9.trans hBridge8
  have hInt11 : (4397096534103616002051712142756845732217374447426505555355789464433532929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34516754496900787080544776504115921243471893175033711467872132210689 : Int) * (32559419344507285168129 : Int) * (7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961 : Int) = (1123845484076000312527342614749855209766882466331994565092133439966455300138389085815930881 : Int) * 4397096534103616002051712142756845732217374447426505555355789464433532929 * 1638282026835423996305409 := rfl
  have hBridge15 : (q11EdgeS003G014082P08LogP3 * (q11EdgeS003G014082P08LogY ^ 2)) = N3.frac (1123845484076000312527342614749855209766882466331994565092133439966455300138389085815930881) (7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1123845484076000312527342614749855209766882466331994565092133439966455300138389085815930881 : Int) * 7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961 = (1123845484076000312527342614749855209766882466331994565092133439966455300138389085815930881 : Int) * 7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961 := rfl
  have hBridge19 : (q11EdgeS003G014082P08LogP3 * (q11EdgeS003G014082P08LogY ^ 2)) = q11EdgeS003G014082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 3 q11EdgeS003G014082P08LogP3 q11EdgeS003G014082P08LogP4 q11EdgeS003G014082P08LogP3_exact hBridge19
theorem q11EdgeS003G014082P08LogP5_exact : (q11EdgeS003G014082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P08LogP5 := by
  have hBridge1 : q11EdgeS003G014082P08LogP5 = N3.frac (36591756394461278687193315870356264981315977480229372103593084712357744556905877882764561814563715170114728091649) (11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049) := rfl
  have hBridge2 : q11EdgeS003G014082P08LogP4 = N3.frac (1123845484076000312527342614749855209766882466331994565092133439966455300138389085815930881) (7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961) := rfl
  have hBridge3 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt4 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge8 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge10 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge9.trans hBridge8
  have hInt11 : (7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1123845484076000312527342614749855209766882466331994565092133439966455300138389085815930881 : Int) * (32559419344507285168129 : Int) * (11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049 : Int) = (36591756394461278687193315870356264981315977480229372103593084712357744556905877882764561814563715170114728091649 : Int) * 7203684222082290076428805139872123268060791553902336407056657214607237740527252414485945142312961 * 1638282026835423996305409 := rfl
  have hBridge15 : (q11EdgeS003G014082P08LogP4 * (q11EdgeS003G014082P08LogY ^ 2)) = N3.frac (36591756394461278687193315870356264981315977480229372103593084712357744556905877882764561814563715170114728091649) (11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36591756394461278687193315870356264981315977480229372103593084712357744556905877882764561814563715170114728091649 : Int) * 11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049 = (36591756394461278687193315870356264981315977480229372103593084712357744556905877882764561814563715170114728091649 : Int) * 11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049 := rfl
  have hBridge19 : (q11EdgeS003G014082P08LogP4 * (q11EdgeS003G014082P08LogY ^ 2)) = q11EdgeS003G014082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 4 q11EdgeS003G014082P08LogP4 q11EdgeS003G014082P08LogP5 q11EdgeS003G014082P08LogP4_exact hBridge19
theorem q11EdgeS003G014082P08LogP6_exact : (q11EdgeS003G014082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P08LogP6 := by
  have hBridge1 : q11EdgeS003G014082P08LogP6 = N3.frac (1191406340999320707041476674419993155844667917594223946306434789089226744357642087174931471012576131921763696097391173134447282285854721) (19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041) := rfl
  have hBridge2 : q11EdgeS003G014082P08LogP5 = N3.frac (36591756394461278687193315870356264981315977480229372103593084712357744556905877882764561814563715170114728091649) (11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049) := rfl
  have hBridge3 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hInt4 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge8 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge10 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge9.trans hBridge8
  have hInt11 : (11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36591756394461278687193315870356264981315977480229372103593084712357744556905877882764561814563715170114728091649 : Int) * (32559419344507285168129 : Int) * (19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041 : Int) = (1191406340999320707041476674419993155844667917594223946306434789089226744357642087174931471012576131921763696097391173134447282285854721 : Int) * 11801666388035338786065685940372143417929727776661938841145658640939576068186824140786696186380520282422606581180815106049 * 1638282026835423996305409 := rfl
  have hBridge15 : (q11EdgeS003G014082P08LogP5 * (q11EdgeS003G014082P08LogY ^ 2)) = N3.frac (1191406340999320707041476674419993155844667917594223946306434789089226744357642087174931471012576131921763696097391173134447282285854721) (19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1191406340999320707041476674419993155844667917594223946306434789089226744357642087174931471012576131921763696097391173134447282285854721 : Int) * 19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041 = (1191406340999320707041476674419993155844667917594223946306434789089226744357642087174931471012576131921763696097391173134447282285854721 : Int) * 19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041 := rfl
  have hBridge19 : (q11EdgeS003G014082P08LogP5 * (q11EdgeS003G014082P08LogY ^ 2)) = q11EdgeS003G014082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08LogY ^ 2) 5 q11EdgeS003G014082P08LogP5 q11EdgeS003G014082P08LogP6 q11EdgeS003G014082P08LogP5_exact hBridge19
def q11EdgeS003G014082P08LogPositive : QI := ⟨((312087211159 : Rat) / 1099511627776), ((312087211199 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P08LogPositive_exact : logPos q11EdgeS003G014082P08LogArgument q11EdgeS003G014082P08LogK = q11EdgeS003G014082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082P08LogArgument q11EdgeS003G014082P08LogK q11EdgeS003G014082P08LogDown q11EdgeS003G014082P08LogUp q11EdgeS003G014082P08LogY q11EdgeS003G014082P08LogH0 q11EdgeS003G014082P08LogP6 q11EdgeS003G014082P08LogPositive
    q11EdgeS003G014082P08LogDown_exact q11EdgeS003G014082P08LogUp_exact q11EdgeS003G014082P08LogY_exact q11EdgeS003G014082P08LogH0_exact q11EdgeS003G014082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P08LogDown = N3.frac (730198102015) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G014082P08LogUp = N3.frac (1460396204031) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082P08LogY = N3.frac (180442288127) (1279953915903) := rfl
  have hBridge7 : q11EdgeS003G014082P08LogH0 = N3.frac (4574105962805060027374102281611091677507954678593987844939012624391647122009868853807712730441849387031758741148350081536268) (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865) := rfl
  have hBridge8 : q11EdgeS003G014082P08LogP6 = N3.frac (1191406340999320707041476674419993155844667917594223946306434789089226744357642087174931471012576131921763696097391173134447282285854721) (19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (730198102015 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730198102014 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1279953915903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1279953915902 rfl
  have hInt15 : (0 : Int) * 1279953915903 ≤ (180442288127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180442288127 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G014082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180442288127 : Int) * (4574105962805060027374102281611091677507954678593987844939012624391647122009868853807712730441849387031758741148350081536268 : Int) * (5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095 : Int) = (825362146063899386592968271116436698231902123449314033966421114713368018081815079056254541561234071113522948069841396263231213256290036 : Int) * 1279953915903 * 4543641559393605432635289087043275215902945194014846453841078576761736786251927294202878031756500308732703533754613815828865 := rfl
  have hBridge21 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogH0) = N3.frac (825362146063899386592968271116436698231902123449314033966421114713368018081815079056254541561234071113522948069841396263231213256290036) (5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (825362146063899386592968271116436698231902123449314033966421114713368018081815079056254541561234071113522948069841396263231213256290036 : Int) * (5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095 : Int) = (1650724292127798773185936542232873396463804246898628067932842229426736036163630158112509083122468142227045896139682792526462426512580072 : Int) * 1 * 5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogH0)) = N3.frac (1650724292127798773185936542232873396463804246898628067932842229426736036163630158112509083122468142227045896139682792526462426512580072) (5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24747215139654622366520700193269294353274728914646631866953778119381542698611237075225677070478417851114872227786922447912382866015940987304763784994164609023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180442288127 : Int) * (1191406340999320707041476674419993155844667917594223946306434789089226744357642087174931471012576131921763696097391173134447282285854721 : Int) * (24747215139654622366520700193269294353274728914646631866953778119381542698611237075225677070478417851114872227786922447912382866015940987304763784994164609023 : Int) = (214980086258934240131255491825242175636291582443170049990388683646974728117015825028360635943931210836750047073213923515752478219116300743145197567 : Int) * 1279953915903 * 19334457930226032282987776979244859562788728006233263857257814517702956663971348693175057947724110460898899224504670113989741383058470912527319041 := rfl
  have hBridge31 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) = N3.frac (214980086258934240131255491825242175636291582443170049990388683646974728117015825028360635943931210836750047073213923515752478219116300743145197567) (24747215139654622366520700193269294353274728914646631866953778119381542698611237075225677070478417851114872227786922447912382866015940987304763784994164609023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1279953915903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (180442288127 : Int) * (180442288127 : Int) * (1638282026835423996305409 : Int) = (32559419344507285168129 : Int) * 1279953915903 * 1279953915903 := rfl
  have hBridge36 : (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) = N3.frac (32559419344507285168129) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G014082P08LogY ^ 2) = (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogY) := pow_two q11EdgeS003G014082P08LogY
  have hBridge38 : (q11EdgeS003G014082P08LogY ^ 2) = N3.frac (32559419344507285168129) (1638282026835423996305409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1638282026835423996305409 - (32559419344507285168129 : Int) * 1) * (1638282026835423996305409 : Int) = (1605722607490916711137280 : Int) * 1 * 1638282026835423996305409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2)) = N3.frac (1605722607490916711137280) (1638282026835423996305409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (24747215139654622366520700193269294353274728914646631866953778119381542698611237075225677070478417851114872227786922447912382866015940987304763784994164609023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1638282026835423996305409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24255385929456189570024496903953866592064464083209161702771367946619997029100363521350749167350713725847746424284463204964851076545996631242905405196767068160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1605722607490916711137280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (214980086258934240131255491825242175636291582443170049990388683646974728117015825028360635943931210836750047073213923515752478219116300743145197567 : Int) * 1638282026835423996305409 * (24255385929456189570024496903953866592064464083209161702771367946619997029100363521350749167350713725847746424284463204964851076545996631242905405196767068160 : Int) = (214980086258934240131255491825242175636291582443170049990388683646974728117015825028360635943931210836750047073213923515752478219116300743145197567 : Int) * 24747215139654622366520700193269294353274728914646631866953778119381542698611237075225677070478417851114872227786922447912382866015940987304763784994164609023 * (1605722607490916711137280 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) / ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2))) = N3.frac (214980086258934240131255491825242175636291582443170049990388683646974728117015825028360635943931210836750047073213923515752478219116300743145197567) (24255385929456189570024496903953866592064464083209161702771367946619997029100363521350749167350713725847746424284463204964851076545996631242905405196767068160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24255385929456189570024496903953866592064464083209161702771367946619997029100363521350749167350713725847746424284463204964851076545996631242905405196767068160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12127692964728094785012248451976933296032232041604580851385683973309998514550181760675374583675356862923873212142231602482425538272998315621452702598383534080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (214980086258934240131255491825242175636291582443170049990388683646974728117015825028360635943931210836750047073213923515752478219116300743145197567 : Int) * (12127692964728094785012248451976933296032232041604580851385683973309998514550181760675374583675356862923873212142231602482425538272998315621452702598383534080 : Int) = (214980086258934240131255491825242175636291582443170049990388683646974728117015825028360635943931210836750047073213923515752478219116300743145197567 : Int) * 1 * 24255385929456189570024496903953866592064464083209161702771367946619997029100363521350749167350713725847746424284463204964851076545996631242905405196767068160 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) / ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2)))) = N3.frac (214980086258934240131255491825242175636291582443170049990388683646974728117015825028360635943931210836750047073213923515752478219116300743145197567) (12127692964728094785012248451976933296032232041604580851385683973309998514550181760675374583675356862923873212142231602482425538272998315621452702598383534080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G014082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G014082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G014082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G014082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1460396204031 : Int) * 549755813888 - (730198102015 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G014082P08LogUp - q11EdgeS003G014082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1460396204030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (730198102015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1460396204030 : Int) = (1 : Int) * 1099511627776 * (730198102015 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G014082P08LogUp - q11EdgeS003G014082P08LogDown) / q11EdgeS003G014082P08LogDown) = N3.frac (1) (1460396204030) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12127692964728094785012248451976933296032232041604580851385683973309998514550181760675374583675356862923873212142231602482425538272998315621452702598383534080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1650724292127798773185936542232873396463804246898628067932842229426736036163630158112509083122468142227045896139682792526462426512580072 : Int) * 12127692964728094785012248451976933296032232041604580851385683973309998514550181760675374583675356862923873212142231602482425538272998315621452702598383534080 - (214980086258934240131255491825242175636291582443170049990388683646974728117015825028360635943931210836750047073213923515752478219116300743145197567 : Int) * 5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095) * (311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720 : Int) = (88353510481283736577264598388508250563866934453897695959503769186610351813308040233748893235876587702807493580973305555537539219754618397534530780326946071919 : Int) * 5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095 * 12127692964728094785012248451976933296032232041604580851385683973309998514550181760675374583675356862923873212142231602482425538272998315621452702598383534080 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) / ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2))))) = N3.frac (88353510481283736577264598388508250563866934453897695959503769186610351813308040233748893235876587702807493580973305555537539219754618397534530780326946071919) (311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G014082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((88353510481283736577264598388508250563866934453897695959503769186610351813308040233748893235876587702807493580973305555537539219754618397534530780326946071919 : Int) * 1 + (0 : Int) * 311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720) * (311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720 : Int) = (88353510481283736577264598388508250563866934453897695959503769186610351813308040233748893235876587702807493580973305555537539219754618397534530780326946071919 : Int) * 311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) / ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2))))) + ((q11EdgeS003G014082P08LogK : Rat) * L2.lo)) = N3.frac (88353510481283736577264598388508250563866934453897695959503769186610351813308040233748893235876587702807493580973305555537539219754618397534530780326946071919) (311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12127692964728094785012248451976933296032232041604580851385683973309998514550181760675374583675356862923873212142231602482425538272998315621452702598383534080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (186766471656812659689188626160444772758896373440710545111339533188973977124072799114400768588600495689027647466990366678229353289404174060570371620015106424832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1650724292127798773185936542232873396463804246898628067932842229426736036163630158112509083122468142227045896139682792526462426512580072 : Int) * 12127692964728094785012248451976933296032232041604580851385683973309998514550181760675374583675356862923873212142231602482425538272998315621452702598383534080 + (214980086258934240131255491825242175636291582443170049990388683646974728117015825028360635943931210836750047073213923515752478219116300743145197567 : Int) * 5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095) * (186766471656812659689188626160444772758896373440710545111339533188973977124072799114400768588600495689027647466990366678229353289404174060570371620015106424832 : Int) = (53012106295391628603133933629147619486537619681936398314951899051670182544311645766253423352399460208757577442355884783177512376137947367669500531085039728215 : Int) * 5815651806405458627599232739787481932617522481070096796913161659967306976578520834495820887679425759537252355349183893863661002449940095 * 12127692964728094785012248451976933296032232041604580851385683973309998514550181760675374583675356862923873212142231602482425538272998315621452702598383534080 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) / ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2))))) = N3.frac (53012106295391628603133933629147619486537619681936398314951899051670182544311645766253423352399460208757577442355884783177512376137947367669500531085039728215) (186766471656812659689188626160444772758896373440710545111339533188973977124072799114400768588600495689027647466990366678229353289404174060570371620015106424832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (186766471656812659689188626160444772758896373440710545111339533188973977124072799114400768588600495689027647466990366678229353289404174060570371620015106424832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1460396204030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((53012106295391628603133933629147619486537619681936398314951899051670182544311645766253423352399460208757577442355884783177512376137947367669500531085039728215 : Int) * 1460396204030 + (1 : Int) * 186766471656812659689188626160444772758896373440710545111339533188973977124072799114400768588600495689027647466990366678229353289404174060570371620015106424832) * (933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160 : Int) = (265060531477597580694093598209646442971557339059686039823917660885904100128445157622143209816978784035436061879792798865261608997091256431009341211205912448947 : Int) * 186766471656812659689188626160444772758896373440710545111339533188973977124072799114400768588600495689027647466990366678229353289404174060570371620015106424832 * 1460396204030 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) / ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2))))) + ((q11EdgeS003G014082P08LogUp - q11EdgeS003G014082P08LogDown) / q11EdgeS003G014082P08LogDown)) = N3.frac (265060531477597580694093598209646442971557339059686039823917660885904100128445157622143209816978784035436061879792798865261608997091256431009341211205912448947) (933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G014082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((265060531477597580694093598209646442971557339059686039823917660885904100128445157622143209816978784035436061879792798865261608997091256431009341211205912448947 : Int) * 1 + (0 : Int) * 933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160) * (933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160 : Int) = (265060531477597580694093598209646442971557339059686039823917660885904100128445157622143209816978784035436061879792798865261608997091256431009341211205912448947 : Int) * 933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) / ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2))))) + ((q11EdgeS003G014082P08LogUp - q11EdgeS003G014082P08LogDown) / q11EdgeS003G014082P08LogDown)) + ((q11EdgeS003G014082P08LogK : Rat) * L2.hi)) = N3.frac (265060531477597580694093598209646442971557339059686039823917660885904100128445157622143209816978784035436061879792798865261608997091256431009341211205912448947) (933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (312087211159 : Int) * 311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720 ≤ (88353510481283736577264598388508250563866934453897695959503769186610351813308040233748893235876587702807493580973305555537539219754618397534530780326946071919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31689877310092564414547680944297127484234546942234002757655677308117911210777025513007370039557435020573707560167737748688604004881897187730237049958945521664 rfl
  have hInt114 : (88353510481283736577264598388508250563866934453897695959503769186610351813308040233748893235876587702807493580973305555537539219754618397534530780326946071919 : Int) * 1099511627776 < ((312087211159 : Int)+1) * 311277452761354432815314376934074621264827289067850908518899221981623295206787998524001280981000826148379412444983944463715588815673623434283952700025177374720 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279587575451261868400766695989777493780592742125616905761243544673505383996010973010993910941443391127805704884816206715026984810791726246553715650066231853055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) / ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2))))) + ((q11EdgeS003G014082P08LogK : Rat) * L2.lo))) = N3.frac (312087211159) 1099511627776 := root129_rdn_cert (312087211159 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((312087211199 : Int)-1) * 933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160 < (265060531477597580694093598209646442971557339059686039823917660885904100128445157622143209816978784035436061879792798865261608997091256431009341211205912448947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 780134927142805027418301669001316182297993749557231142884523127426584401352474019031409510514166731963481227246627964906471779556214937209412594872102988808191 rfl
  have hInt118 : (265060531477597580694093598209646442971557339059686039823917660885904100128445157622143209816978784035436061879792798865261608997091256431009341211205912448947 : Int) * 1099511627776 ≤ (312087211199 : Int) * 933832358284063298445943130802223863794481867203552725556697665944869885620363995572003842943002478445138237334951833391146766447020870302851858100075532124160 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153697431141258271027641461800907681496488117646321582672174538518285484267889976540594332428835746481657010088323868484674986890805933093439263227972543315968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) / ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2))))) + ((q11EdgeS003G014082P08LogUp - q11EdgeS003G014082P08LogDown) / q11EdgeS003G014082P08LogDown)) + ((q11EdgeS003G014082P08LogK : Rat) * L2.hi))) = N3.frac (312087211199) 1099511627776 := root129_rup_cert (312087211199 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G014082P08LogPositive.lo = N3.frac (312087211159) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G014082P08LogPositive.hi = N3.frac (312087211199) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (312087211159 : Int) * 1099511627776 = (312087211159 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) / ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2))))) + ((q11EdgeS003G014082P08LogK : Rat) * L2.lo))) = q11EdgeS003G014082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (312087211199 : Int) * 1099511627776 = (312087211199 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P08LogY * q11EdgeS003G014082P08LogP6) / ((1 : Rat) - (q11EdgeS003G014082P08LogY ^ 2))))) + ((q11EdgeS003G014082P08LogUp - q11EdgeS003G014082P08LogDown) / q11EdgeS003G014082P08LogDown)) + ((q11EdgeS003G014082P08LogK : Rat) * L2.hi))) = q11EdgeS003G014082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G014082P08LogValue : QI := ⟨((312087211159 : Rat) / 1099511627776), ((312087211199 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P08LogValue_exact : logI q11EdgeS003G014082P08LogArgument = q11EdgeS003G014082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082P08LogArgument q11EdgeS003G014082P08LogK q11EdgeS003G014082P08LogPositive q11EdgeS003G014082P08LogValue q11EdgeS003G014082P08LogK_exact q11EdgeS003G014082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P08LogArgument = N3.frac (54635795769768700438638721937044410927521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (54635795769768700438638721937044410927521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54635795769768700438638721937044410927520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P08LogPositive.lo = N3.frac (312087211159) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G014082P08LogPositive.hi = N3.frac (312087211199) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G014082P08LogValue.lo = N3.frac (312087211159) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G014082P08LogValue.hi = N3.frac (312087211199) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (312087211159 : Int) * 1099511627776 = (312087211159 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G014082P08LogPositive.lo = q11EdgeS003G014082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (312087211199 : Int) * 1099511627776 = (312087211199 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G014082P08LogPositive.hi = q11EdgeS003G014082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082P08AtanMagnitude : Rat := ((227336390183747717039 : Rat) / 54350358490000000000)
def q11EdgeS003G014082P08AtanReduced : Rat := ((54350358490000000000 : Rat) / 227336390183747717039)
def q11EdgeS003G014082P08AtanRatio : Rat := ((-9934956223747717039 : Rat) / 963695919224990868156)
def q11EdgeS003G014082P08AtanDown : Rat := ((-11335110663 : Rat) / 1099511627776)
def q11EdgeS003G014082P08AtanUp : Rat := ((-5667555331 : Rat) / 549755813888)
def q11EdgeS003G014082P08AtanIndex : Nat := 1
theorem q11EdgeS003G014082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082P08AtanArgument = q11EdgeS003G014082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082P08AtanArgument = N3.frac (227336390183747717039) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (227336390183747717039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227336390183747717039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082P08AtanMagnitude = N3.frac (227336390183747717039) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227336390183747717039 : Int) * 54350358490000000000 = (227336390183747717039 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082P08AtanArgument = q11EdgeS003G014082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082P08AtanMagnitude = q11EdgeS003G014082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G014082P08AtanMagnitude = N3.frac (227336390183747717039) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (227336390183747717039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172986031693747717038 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (227336390183747717039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227336390183747717039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (227336390183747717039 : Int) = (54350358490000000000 : Int) * 1 * (227336390183747717039 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082P08AtanMagnitude) = N3.frac (54350358490000000000) (227336390183747717039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082P08AtanReduced = N3.frac (54350358490000000000) (227336390183747717039) := rfl
  have hInt14 : (227336390183747717039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (227336390183747717039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 227336390183747717039 = (54350358490000000000 : Int) * 227336390183747717039 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082P08AtanMagnitude) = q11EdgeS003G014082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082P08AtanIndex_exact : atIdx q11EdgeS003G014082P08AtanReduced = q11EdgeS003G014082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G014082P08AtanReduced = N3.frac (54350358490000000000) (227336390183747717039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (227336390183747717039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227336390183747717038 rfl
  have hInt12 : (1 : Int) * 227336390183747717039 ≤ (54350358490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207466477736252282961 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (227336390183747717039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227336390183747717038 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (54350358490000000000 : Int) * 8 < (3 : Int) * 227336390183747717039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247206302631243151116 rfl
  have hBridge25 : q11EdgeS003G014082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G014082P08AtanIndex]
theorem q11EdgeS003G014082P08AtanRatio_exact : (q11EdgeS003G014082P08AtanReduced - (q11EdgeS003G014082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082P08AtanReduced * ((q11EdgeS003G014082P08AtanIndex : Rat) / 4)) = q11EdgeS003G014082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G014082P08AtanReduced = N3.frac (54350358490000000000) (227336390183747717039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G014082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G014082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (227336390183747717039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (909345560734990868156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 4 - (1 : Int) * 227336390183747717039) * (909345560734990868156 : Int) = (-9934956223747717039 : Int) * 227336390183747717039 * 4 := rfl
  have hBridge16 : (q11EdgeS003G014082P08AtanReduced - ((q11EdgeS003G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-9934956223747717039) (909345560734990868156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (227336390183747717039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (227336390183747717039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (1 : Int) * (227336390183747717039 : Int) = (13587589622500000000 : Int) * 227336390183747717039 * 4 := rfl
  have hBridge22 : (q11EdgeS003G014082P08AtanReduced * ((q11EdgeS003G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (13587589622500000000) (227336390183747717039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (227336390183747717039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227336390183747717039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 227336390183747717039 + (13587589622500000000 : Int) * 1) * (227336390183747717039 : Int) = (240923979806247717039 : Int) * 1 * 227336390183747717039 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082P08AtanReduced * ((q11EdgeS003G014082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (240923979806247717039) (227336390183747717039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (909345560734990868156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (227336390183747717039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (963695919224990868156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240923979806247717039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-9934956223747717039 : Int) * 227336390183747717039 * (963695919224990868156 : Int) = (-9934956223747717039 : Int) * 909345560734990868156 * (240923979806247717039 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082P08AtanReduced - ((q11EdgeS003G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P08AtanReduced * ((q11EdgeS003G014082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9934956223747717039) (963695919224990868156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082P08AtanRatio = N3.frac (-9934956223747717039) (963695919224990868156) := rfl
  have hInt35 : (963695919224990868156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (963695919224990868156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-9934956223747717039 : Int) * 963695919224990868156 = (-9934956223747717039 : Int) * 963695919224990868156 := rfl
  have hBridge38 : ((q11EdgeS003G014082P08AtanReduced - ((q11EdgeS003G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P08AtanReduced * ((q11EdgeS003G014082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082P08AtanDown_exact : rdn q11EdgeS003G014082P08AtanRatio = q11EdgeS003G014082P08AtanDown := by
  have hBridge1 : q11EdgeS003G014082P08AtanRatio = N3.frac (-9934956223747717039) (963695919224990868156) := rfl
  have hInt2 : 0 < (963695919224990868156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-11335110663 : Int) * 963695919224990868156 ≤ (-9934956223747717039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 440626256997961872164 rfl
  have hInt4 : (-9934956223747717039 : Int) * 1099511627776 < ((-11335110663 : Int)+1) * 963695919224990868156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523069662227028995991 rfl
  have hBridge5 : (rdn q11EdgeS003G014082P08AtanRatio) = N3.frac (-11335110663) 1099511627776 := root129_rdn_cert (-11335110663 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-11335110663 : Int) * 1099511627776 = (-11335110663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082P08AtanRatio) = q11EdgeS003G014082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082P08AtanUp_exact : rup q11EdgeS003G014082P08AtanRatio = q11EdgeS003G014082P08AtanUp := by
  have hBridge1 : q11EdgeS003G014082P08AtanRatio = N3.frac (-9934956223747717039) (963695919224990868156) := rfl
  have hInt2 : 0 < (963695919224990868156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-11335110662 : Int)-1) * 963695919224990868156 < (-9934956223747717039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 440626256997961872163 rfl
  have hInt4 : (-9934956223747717039 : Int) * 1099511627776 ≤ (-11335110662 : Int) * 963695919224990868156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 523069662227028995992 rfl
  have hBridge5 : (rup q11EdgeS003G014082P08AtanRatio) = N3.frac (-11335110662) 1099511627776 := root129_rup_cert (-11335110662 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P08AtanUp = N3.frac (-5667555331) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-11335110662 : Int) * 549755813888 = (-5667555331 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082P08AtanRatio) = q11EdgeS003G014082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082P08AtanH0 : Rat := ((994130985287750945300679929944732530830100139687223325701705620881391885508250307786581233923752274986625515957748809126157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G014082P08AtanH1 : Rat := ((822302572836116063632890914736520774625067331021805449187284273060799876320440405729404566596465961 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G014082P08AtanH2 : Rat := ((136036896905911604682257235023087800731552391447324000334077892165842848557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G014082P08AtanH3 : Rat := ((16075189204484034999720576417079656593605344657831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G014082P08AtanH4 : Rat := ((13297027653157238815071815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G014082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P08AtanP1 : Rat := ((128484733742456299569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G014082P08AtanP2 : Rat := ((16508326804869888379823316923692669585761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G014082P08AtanP3 : Rat := ((2121067974057161939840831917112726670972114890468104152837009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G014082P08AtanP4 : Rat := ((272524853896385657731007496904516675251854202912807236656326653421844315333949121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G014082P08AtanP5 : Rat := ((35015283291078915463090750843463154455706867846126412682798864911349942915338340561331921856980228849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G014082P08AtanP6 : Rat := ((4498929350570953395859473961176021066446676471455852633011551501901301105036884137027294288966565881831273881023320066081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G014082P08AtanH6_exact : hsum (-q11EdgeS003G014082P08AtanDown ^ 2) 6 0 = q11EdgeS003G014082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge8 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (-128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082P08AtanH5_exact : hsum (-q11EdgeS003G014082P08AtanDown ^ 2) 5 1 = q11EdgeS003G014082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge8 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (-128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-128484733742456299569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH6)) = q11EdgeS003G014082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P08AtanDown ^ 2) 5 0 q11EdgeS003G014082P08AtanH6 q11EdgeS003G014082P08AtanH5 q11EdgeS003G014082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1a4587fea5e31ed4 : q11EdgeS003G014082P08AtanH4 = N3.frac (13297027653157238815071815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanH4_exact : hsum (-q11EdgeS003G014082P08AtanDown ^ 2) 4 2 = q11EdgeS003G014082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge8 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (-128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P08AtanH4 = N3.frac (13297027653157238815071815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a4587fea5e31ed4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-128484733742456299569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-128484733742456299569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH5) = N3.frac (-128484733742456299569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-128484733742456299569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297027653157238815071815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH5)) = N3.frac (13297027653157238815071815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297027653157238815071815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297027653157238815071815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH5)) = q11EdgeS003G014082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P08AtanDown ^ 2) 4 1 q11EdgeS003G014082P08AtanH5 q11EdgeS003G014082P08AtanH4 q11EdgeS003G014082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_43c5906875358885 : q11EdgeS003G014082P08AtanH3 = N3.frac (16075189204484034999720576417079656593605344657831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanH3_exact : hsum (-q11EdgeS003G014082P08AtanDown ^ 2) 3 3 = q11EdgeS003G014082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge8 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (-128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P08AtanH3 = N3.frac (16075189204484034999720576417079656593605344657831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43c5906875358885
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P08AtanH4 = N3.frac (13297027653157238815071815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a4587fea5e31ed4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-128484733742456299569 : Int) * (13297027653157238815071815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-189829450842442931422391828493803229987616415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH4) = N3.frac (-189829450842442931422391828493803229987616415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-189829450842442931422391828493803229987616415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075189204484034999720576417079656593605344657831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH4)) = N3.frac (16075189204484034999720576417079656593605344657831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075189204484034999720576417079656593605344657831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075189204484034999720576417079656593605344657831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH4)) = q11EdgeS003G014082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P08AtanDown ^ 2) 3 2 q11EdgeS003G014082P08AtanH4 q11EdgeS003G014082P08AtanH3 q11EdgeS003G014082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_03c0ca943e82085b : q11EdgeS003G014082P08AtanH2 = N3.frac (136036896905911604682257235023087800731552391447324000334077892165842848557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanH2_exact : hsum (-q11EdgeS003G014082P08AtanDown ^ 2) 2 4 = q11EdgeS003G014082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge8 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (-128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P08AtanH2 = N3.frac (136036896905911604682257235023087800731552391447324000334077892165842848557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03c0ca943e82085b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P08AtanH3 = N3.frac (16075189204484034999720576417079656593605344657831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43c5906875358885
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-128484733742456299569 : Int) * (16075189204484034999720576417079656593605344657831 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2065416404797739131334506823384997432773722419731888257157066737774839 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH3) = N3.frac (-2065416404797739131334506823384997432773722419731888257157066737774839) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2065416404797739131334506823384997432773722419731888257157066737774839 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136036896905911604682257235023087800731552391447324000334077892165842848557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH3)) = N3.frac (136036896905911604682257235023087800731552391447324000334077892165842848557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136036896905911604682257235023087800731552391447324000334077892165842848557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136036896905911604682257235023087800731552391447324000334077892165842848557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH3)) = q11EdgeS003G014082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P08AtanDown ^ 2) 2 3 q11EdgeS003G014082P08AtanH3 q11EdgeS003G014082P08AtanH2 q11EdgeS003G014082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5ca6a306fa41626a : q11EdgeS003G014082P08AtanH1 = N3.frac (822302572836116063632890914736520774625067331021805449187284273060799876320440405729404566596465961) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanH1_exact : hsum (-q11EdgeS003G014082P08AtanDown ^ 2) 1 5 = q11EdgeS003G014082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge8 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (-128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P08AtanH1 = N3.frac (822302572836116063632890914736520774625067331021805449187284273060799876320440405729404566596465961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ca6a306fa41626a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P08AtanH2 = N3.frac (136036896905911604682257235023087800731552391447324000334077892165842848557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03c0ca943e82085b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-128484733742456299569 : Int) * (136036896905911604682257235023087800731552391447324000334077892165842848557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-17478664478106029730814046252263165657970028501955747442248650251572701702068676478612291371933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH2) = N3.frac (-17478664478106029730814046252263165657970028501955747442248650251572701702068676478612291371933) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-17478664478106029730814046252263165657970028501955747442248650251572701702068676478612291371933 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822302572836116063632890914736520774625067331021805449187284273060799876320440405729404566596465961 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH2)) = N3.frac (822302572836116063632890914736520774625067331021805449187284273060799876320440405729404566596465961) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822302572836116063632890914736520774625067331021805449187284273060799876320440405729404566596465961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822302572836116063632890914736520774625067331021805449187284273060799876320440405729404566596465961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH2)) = q11EdgeS003G014082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P08AtanDown ^ 2) 1 4 q11EdgeS003G014082P08AtanH2 q11EdgeS003G014082P08AtanH1 q11EdgeS003G014082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3228de086a7df54 : q11EdgeS003G014082P08AtanH0 = N3.frac (994130985287750945300679929944732530830100139687223325701705620881391885508250307786581233923752274986625515957748809126157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanH0_exact : hsum (-q11EdgeS003G014082P08AtanDown ^ 2) 0 6 = q11EdgeS003G014082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge8 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (-128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P08AtanH0 = N3.frac (994130985287750945300679929944732530830100139687223325701705620881391885508250307786581233923752274986625515957748809126157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3228de086a7df54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P08AtanH1 = N3.frac (822302572836116063632890914736520774625067331021805449187284273060799876320440405729404566596465961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ca6a306fa41626a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-128484733742456299569 : Int) * (822302572836116063632890914736520774625067331021805449187284273060799876320440405729404566596465961 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-35217775708861716848951276427040786836590552027726738098231386757448968233552145832227089100790116197205251758975823603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH1) = N3.frac (-35217775708861716848951276427040786836590552027726738098231386757448968233552145832227089100790116197205251758975823603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-35217775708861716848951276427040786836590552027726738098231386757448968233552145832227089100790116197205251758975823603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994130985287750945300679929944732530830100139687223325701705620881391885508250307786581233923752274986625515957748809126157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH1)) = N3.frac (994130985287750945300679929944732530830100139687223325701705620881391885508250307786581233923752274986625515957748809126157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994130985287750945300679929944732530830100139687223325701705620881391885508250307786581233923752274986625515957748809126157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994130985287750945300679929944732530830100139687223325701705620881391885508250307786581233923752274986625515957748809126157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P08AtanDown ^ 2)) * q11EdgeS003G014082P08AtanH1)) = q11EdgeS003G014082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P08AtanDown ^ 2) 0 5 q11EdgeS003G014082P08AtanH1 q11EdgeS003G014082P08AtanH0 q11EdgeS003G014082P08AtanH1_exact hBridge33
theorem q11EdgeS003G014082P08AtanP0_exact : (q11EdgeS003G014082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G014082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_edba01db46f78a36 : q11EdgeS003G014082P08AtanP1 = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanP1_exact : (q11EdgeS003G014082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G014082P08AtanP1 = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edba01db46f78a36
  have hBridge2 : q11EdgeS003G014082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge10 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (128484733742456299569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P08AtanP0 * (q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128484733742456299569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (128484733742456299569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P08AtanP0 * (q11EdgeS003G014082P08AtanDown ^ 2)) = q11EdgeS003G014082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08AtanDown ^ 2) 0 q11EdgeS003G014082P08AtanP0 q11EdgeS003G014082P08AtanP1 q11EdgeS003G014082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_137345d7632d3794 : q11EdgeS003G014082P08AtanP2 = N3.frac (16508326804869888379823316923692669585761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanP2_exact : (q11EdgeS003G014082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G014082P08AtanP2 = N3.frac (16508326804869888379823316923692669585761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_137345d7632d3794
  have hBridge2 : q11EdgeS003G014082P08AtanP1 = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edba01db46f78a36
  have hBridge3 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge10 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128484733742456299569 : Int) * (128484733742456299569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16508326804869888379823316923692669585761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P08AtanP1 * (q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (16508326804869888379823316923692669585761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16508326804869888379823316923692669585761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16508326804869888379823316923692669585761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P08AtanP1 * (q11EdgeS003G014082P08AtanDown ^ 2)) = q11EdgeS003G014082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08AtanDown ^ 2) 1 q11EdgeS003G014082P08AtanP1 q11EdgeS003G014082P08AtanP2 q11EdgeS003G014082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_960c79607106bbf2 : q11EdgeS003G014082P08AtanP3 = N3.frac (2121067974057161939840831917112726670972114890468104152837009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanP3_exact : (q11EdgeS003G014082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G014082P08AtanP3 = N3.frac (2121067974057161939840831917112726670972114890468104152837009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_960c79607106bbf2
  have hBridge2 : q11EdgeS003G014082P08AtanP2 = N3.frac (16508326804869888379823316923692669585761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_137345d7632d3794
  have hBridge3 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge10 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16508326804869888379823316923692669585761 : Int) * (128484733742456299569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2121067974057161939840831917112726670972114890468104152837009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P08AtanP2 * (q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (2121067974057161939840831917112726670972114890468104152837009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2121067974057161939840831917112726670972114890468104152837009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2121067974057161939840831917112726670972114890468104152837009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P08AtanP2 * (q11EdgeS003G014082P08AtanDown ^ 2)) = q11EdgeS003G014082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08AtanDown ^ 2) 2 q11EdgeS003G014082P08AtanP2 q11EdgeS003G014082P08AtanP3 q11EdgeS003G014082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_737151a03c7c9a30 : q11EdgeS003G014082P08AtanP4 = N3.frac (272524853896385657731007496904516675251854202912807236656326653421844315333949121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanP4_exact : (q11EdgeS003G014082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G014082P08AtanP4 = N3.frac (272524853896385657731007496904516675251854202912807236656326653421844315333949121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_737151a03c7c9a30
  have hBridge2 : q11EdgeS003G014082P08AtanP3 = N3.frac (2121067974057161939840831917112726670972114890468104152837009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_960c79607106bbf2
  have hBridge3 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge10 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2121067974057161939840831917112726670972114890468104152837009 : Int) * (128484733742456299569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (272524853896385657731007496904516675251854202912807236656326653421844315333949121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P08AtanP3 * (q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (272524853896385657731007496904516675251854202912807236656326653421844315333949121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272524853896385657731007496904516675251854202912807236656326653421844315333949121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (272524853896385657731007496904516675251854202912807236656326653421844315333949121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P08AtanP3 * (q11EdgeS003G014082P08AtanDown ^ 2)) = q11EdgeS003G014082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08AtanDown ^ 2) 3 q11EdgeS003G014082P08AtanP3 q11EdgeS003G014082P08AtanP4 q11EdgeS003G014082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_caa9ac76d0d86197 : q11EdgeS003G014082P08AtanP5 = N3.frac (35015283291078915463090750843463154455706867846126412682798864911349942915338340561331921856980228849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanP5_exact : (q11EdgeS003G014082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G014082P08AtanP5 = N3.frac (35015283291078915463090750843463154455706867846126412682798864911349942915338340561331921856980228849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_caa9ac76d0d86197
  have hBridge2 : q11EdgeS003G014082P08AtanP4 = N3.frac (272524853896385657731007496904516675251854202912807236656326653421844315333949121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_737151a03c7c9a30
  have hBridge3 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge10 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272524853896385657731007496904516675251854202912807236656326653421844315333949121 : Int) * (128484733742456299569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (35015283291078915463090750843463154455706867846126412682798864911349942915338340561331921856980228849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P08AtanP4 * (q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (35015283291078915463090750843463154455706867846126412682798864911349942915338340561331921856980228849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35015283291078915463090750843463154455706867846126412682798864911349942915338340561331921856980228849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (35015283291078915463090750843463154455706867846126412682798864911349942915338340561331921856980228849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P08AtanP4 * (q11EdgeS003G014082P08AtanDown ^ 2)) = q11EdgeS003G014082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08AtanDown ^ 2) 4 q11EdgeS003G014082P08AtanP4 q11EdgeS003G014082P08AtanP5 q11EdgeS003G014082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3bc814f7dde6374b : q11EdgeS003G014082P08AtanP6 = N3.frac (4498929350570953395859473961176021066446676471455852633011551501901301105036884137027294288966565881831273881023320066081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanP6_exact : (q11EdgeS003G014082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G014082P08AtanP6 = N3.frac (4498929350570953395859473961176021066446676471455852633011551501901301105036884137027294288966565881831273881023320066081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bc814f7dde6374b
  have hBridge2 : q11EdgeS003G014082P08AtanP5 = N3.frac (35015283291078915463090750843463154455706867846126412682798864911349942915338340561331921856980228849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_caa9ac76d0d86197
  have hBridge3 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11335110663 : Int) * (-11335110663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128484733742456299569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P08AtanDown ^ 2) = (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanDown) := pow_two q11EdgeS003G014082P08AtanDown
  have hBridge10 : (q11EdgeS003G014082P08AtanDown ^ 2) = N3.frac (128484733742456299569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35015283291078915463090750843463154455706867846126412682798864911349942915338340561331921856980228849 : Int) * (128484733742456299569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4498929350570953395859473961176021066446676471455852633011551501901301105036884137027294288966565881831273881023320066081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P08AtanP5 * (q11EdgeS003G014082P08AtanDown ^ 2)) = N3.frac (4498929350570953395859473961176021066446676471455852633011551501901301105036884137027294288966565881831273881023320066081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4498929350570953395859473961176021066446676471455852633011551501901301105036884137027294288966565881831273881023320066081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4498929350570953395859473961176021066446676471455852633011551501901301105036884137027294288966565881831273881023320066081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P08AtanP5 * (q11EdgeS003G014082P08AtanDown ^ 2)) = q11EdgeS003G014082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P08AtanDown ^ 2) 5 q11EdgeS003G014082P08AtanP5 q11EdgeS003G014082P08AtanP6 q11EdgeS003G014082P08AtanP5_exact hBridge19
def q11EdgeS003G014082P08AtanSeries : QI := ⟨((-177097479425521952334486462051746660826627941452168942638876720049142059124602641608596123525999150861552329961430692996735186663772916800217918576513608917863 : Rat) / (5005 * 2 ^ 520)), ((-177097479409897600840154881666867985311344332970154031824021943590979404308630914117288508438467763272222892412275564190450929735174887223105033532167680875673 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G014082P08AtanShifted : QI := ⟨((384467051171881762278972278196862442864719311175621547393728943742289098268619193331833696021460555817537913845013539843756853208632762709068404578175815022774937329865989961 : Rat) / (477313995361328125 * 2 ^ 520)), ((384467051173371816555313706254898520091240614541464107576995421340038798661341420152257895957415284528685493853583801689721821409994646947463015993493780515449949251900924087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G014082P08AtanPositive : QI := ⟨((2189018835322238953441682807952367975123140809228749954410535948290251996248069874582031653787016643414278597923955431022525869196642252542215180893018991056048375162781966153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2189018835323729007726215896006664147379370119810903581472224572608224466276474038051116428548474070199021561338571268021760931325033355858310358492843034744839341725109313719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G014082P08AtanValue : QI := ⟨((1469086646635 : Rat) / 1099511627776), ((1469086646637 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c0fafb22fb263f27 : q11EdgeS003G014082P08AtanSeries.lo = N3.frac (-177097479425521952334486462051746660826627941452168942638876720049142059124602641608596123525999150861552329961430692996735186663772916800217918576513608917863) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18a6942a07b93afb : q11EdgeS003G014082P08AtanSeries.hi = N3.frac (-177097479409897600840154881666867985311344332970154031824021943590979404308630914117288508438467763272222892412275564190450929735174887223105033532167680875673) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanSeries_exact : atser q11EdgeS003G014082P08AtanRatio = q11EdgeS003G014082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082P08AtanRatio q11EdgeS003G014082P08AtanDown q11EdgeS003G014082P08AtanUp q11EdgeS003G014082P08AtanH0 q11EdgeS003G014082P08AtanP6 q11EdgeS003G014082P08AtanSeries
    q11EdgeS003G014082P08AtanDown_exact q11EdgeS003G014082P08AtanUp_exact q11EdgeS003G014082P08AtanH0_exact q11EdgeS003G014082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P08AtanDown = N3.frac (-11335110663) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082P08AtanUp = N3.frac (-5667555331) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G014082P08AtanH0 = N3.frac (994130985287750945300679929944732530830100139687223325701705620881391885508250307786581233923752274986625515957748809126157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3228de086a7df54
  have hBridge7 : q11EdgeS003G014082P08AtanP6 = N3.frac (4498929350570953395859473961176021066446676471455852633011551501901301105036884137027294288966565881831273881023320066081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bc814f7dde6374b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11335110663 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11335110662 rfl
  have hBridge11 : q11EdgeS003G014082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-11335110663 : Int) * (994130985287750945300679929944732530830100139687223325701705620881391885508250307786581233923752274986625515957748809126157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-11268584731753881863366066815066630710895244334726434604023725340539700619706243238264708872964821741171407068320555183801453922912091 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanH0) = N3.frac (-11268584731753881863366066815066630710895244334726434604023725340539700619706243238264708872964821741171407068320555183801453922912091) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G014082P08AtanDown) = N3.frac (11335110663) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11335110663) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11335110663 : Int) * (4498929350570953395859473961176021066446676471455852633011551501901301105036884137027294288966565881831273881023320066081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (50995862053740478975482783346897164410192353992510450314205863231375102929277268389913636616903924177637670535660828632696607721703 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G014082P08AtanDown) * q11EdgeS003G014082P08AtanP6) = N3.frac (50995862053740478975482783346897164410192353992510450314205863231375102929277268389913636616903924177637670535660828632696607721703) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (50995862053740478975482783346897164410192353992510450314205863231375102929277268389913636616903924177637670535660828632696607721703 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (50995862053740478975482783346897164410192353992510450314205863231375102929277268389913636616903924177637670535660828632696607721703 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G014082P08AtanDown) * q11EdgeS003G014082P08AtanP6) / (13 : Rat)) = N3.frac (50995862053740478975482783346897164410192353992510450314205863231375102929277268389913636616903924177637670535660828632696607721703) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-11268584731753881863366066815066630710895244334726434604023725340539700619706243238264708872964821741171407068320555183801453922912091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (50995862053740478975482783346897164410192353992510450314205863231375102929277268389913636616903924177637670535660828632696607721703 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-177097479425521952334486462051746660826627941452168942638876720049142059124602641608596123525999150861552329961430692996735186663772916800217918576513608917863 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanH0) - (((-q11EdgeS003G014082P08AtanDown) * q11EdgeS003G014082P08AtanP6) / (13 : Rat))) = N3.frac (-177097479425521952334486462051746660826627941452168942638876720049142059124602641608596123525999150861552329961430692996735186663772916800217918576513608917863) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-11268584731753881863366066815066630710895244334726434604023725340539700619706243238264708872964821741171407068320555183801453922912091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (50995862053740478975482783346897164410192353992510450314205863231375102929277268389913636616903924177637670535660828632696607721703 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-177097479425521952334486422784932879446459130330425765528060124201029484891555899670081435367169895318055669727930497980713569882766604341379871400125663206553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanH0) + (((-q11EdgeS003G014082P08AtanDown) * q11EdgeS003G014082P08AtanP6) / (13 : Rat))) = N3.frac (-177097479425521952334486422784932879446459130330425765528060124201029484891555899670081435367169895318055669727930497980713569882766604341379871400125663206553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-5667555331 : Int) * 1099511627776 - (-11335110663 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G014082P08AtanUp - q11EdgeS003G014082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-177097479425521952334486422784932879446459130330425765528060124201029484891555899670081435367169895318055669727930497980713569882766604341379871400125663206553 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-177097479409897600840154881666867985311344332970154031824021943590979404308630914117288508438467763272222892412275564190450929735174887223105033532167680875673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanH0) + (((-q11EdgeS003G014082P08AtanDown) * q11EdgeS003G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P08AtanUp - q11EdgeS003G014082P08AtanDown)) = N3.frac (-177097479409897600840154881666867985311344332970154031824021943590979404308630914117288508438467763272222892412275564190450929735174887223105033532167680875673) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G014082P08AtanSeries.lo = N3.frac (-177097479425521952334486462051746660826627941452168942638876720049142059124602641608596123525999150861552329961430692996735186663772916800217918576513608917863) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0fafb22fb263f27
  have hBridge53 : q11EdgeS003G014082P08AtanSeries.hi = N3.frac (-177097479409897600840154881666867985311344332970154031824021943590979404308630914117288508438467763272222892412275564190450929735174887223105033532167680875673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18a6942a07b93afb
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-177097479425521952334486462051746660826627941452168942638876720049142059124602641608596123525999150861552329961430692996735186663772916800217918576513608917863 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-177097479425521952334486462051746660826627941452168942638876720049142059124602641608596123525999150861552329961430692996735186663772916800217918576513608917863 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanH0) - (((-q11EdgeS003G014082P08AtanDown) * q11EdgeS003G014082P08AtanP6) / (13 : Rat))) = q11EdgeS003G014082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-177097479409897600840154881666867985311344332970154031824021943590979404308630914117288508438467763272222892412275564190450929735174887223105033532167680875673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-177097479409897600840154881666867985311344332970154031824021943590979404308630914117288508438467763272222892412275564190450929735174887223105033532167680875673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G014082P08AtanDown * q11EdgeS003G014082P08AtanH0) + (((-q11EdgeS003G014082P08AtanDown) * q11EdgeS003G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P08AtanUp - q11EdgeS003G014082P08AtanDown)) = q11EdgeS003G014082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f68df1687fb89fff : q11EdgeS003G014082P08AtanShifted.lo = N3.frac (384467051171881762278972278196862442864719311175621547393728943742289098268619193331833696021460555817537913845013539843756853208632762709068404578175815022774937329865989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08415bffe9a3063a : q11EdgeS003G014082P08AtanShifted.hi = N3.frac (384467051173371816555313706254898520091240614541464107576995421340038798661341420152257895957415284528685493853583801689721821409994646947463015993493780515449949251900924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanShifted_exact : atanS q11EdgeS003G014082P08AtanReduced = q11EdgeS003G014082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082P08AtanReduced q11EdgeS003G014082P08AtanRatio q11EdgeS003G014082P08AtanIndex q11EdgeS003G014082P08AtanSeries q11EdgeS003G014082P08AtanShifted
    q11EdgeS003G014082P08AtanIndex_exact q11EdgeS003G014082P08AtanRatio_exact q11EdgeS003G014082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G014082P08AtanSeries.lo = N3.frac (-177097479425521952334486462051746660826627941452168942638876720049142059124602641608596123525999150861552329961430692996735186663772916800217918576513608917863) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0fafb22fb263f27
  have hBridge9 : q11EdgeS003G014082P08AtanSeries.hi = N3.frac (-177097479409897600840154881666867985311344332970154031824021943590979404308630914117288508438467763272222892412275564190450929735174887223105033532167680875673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18a6942a07b93afb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-177097479425521952334486462051746660826627941452168942638876720049142059124602641608596123525999150861552329961430692996735186663772916800217918576513608917863 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (384467051171881762278972278196862442864719311175621547393728943742289098268619193331833696021460555817537913845013539843756853208632762709068404578175815022774937329865989961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G014082P08AtanSeries.lo) = N3.frac (384467051171881762278972278196862442864719311175621547393728943742289098268619193331833696021460555817537913845013539843756853208632762709068404578175815022774937329865989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-177097479409897600840154881666867985311344332970154031824021943590979404308630914117288508438467763272222892412275564190450929735174887223105033532167680875673 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (384467051173371816555313706254898520091240614541464107576995421340038798661341420152257895957415284528685493853583801689721821409994646947463015993493780515449949251900924087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G014082P08AtanSeries.hi) = N3.frac (384467051173371816555313706254898520091240614541464107576995421340038798661341420152257895957415284528685493853583801689721821409994646947463015993493780515449949251900924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G014082P08AtanShifted.lo = N3.frac (384467051171881762278972278196862442864719311175621547393728943742289098268619193331833696021460555817537913845013539843756853208632762709068404578175815022774937329865989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f68df1687fb89fff
  have hBridge21 : q11EdgeS003G014082P08AtanShifted.hi = N3.frac (384467051173371816555313706254898520091240614541464107576995421340038798661341420152257895957415284528685493853583801689721821409994646947463015993493780515449949251900924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08415bffe9a3063a
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (384467051171881762278972278196862442864719311175621547393728943742289098268619193331833696021460555817537913845013539843756853208632762709068404578175815022774937329865989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (384467051171881762278972278196862442864719311175621547393728943742289098268619193331833696021460555817537913845013539843756853208632762709068404578175815022774937329865989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G014082P08AtanSeries.lo) = q11EdgeS003G014082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (384467051173371816555313706254898520091240614541464107576995421340038798661341420152257895957415284528685493853583801689721821409994646947463015993493780515449949251900924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (384467051173371816555313706254898520091240614541464107576995421340038798661341420152257895957415284528685493853583801689721821409994646947463015993493780515449949251900924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G014082P08AtanSeries.hi) = q11EdgeS003G014082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G014082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_15cfc15f98626add : q11EdgeS003G014082P08AtanPositive.lo = N3.frac (2189018835322238953441682807952367975123140809228749954410535948290251996248069874582031653787016643414278597923955431022525869196642252542215180893018991056048375162781966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be72d90ff812d32c : q11EdgeS003G014082P08AtanPositive.hi = N3.frac (2189018835323729007726215896006664147379370119810903581472224572608224466276474038051116428548474070199021561338571268021760931325033355858310358492843034744839341725109313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P08AtanPositive_exact : atanP q11EdgeS003G014082P08AtanMagnitude = q11EdgeS003G014082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082P08AtanMagnitude q11EdgeS003G014082P08AtanReduced q11EdgeS003G014082P08AtanShifted q11EdgeS003G014082P08AtanPositive
    q11EdgeS003G014082P08AtanReduced_exact q11EdgeS003G014082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P08AtanMagnitude = N3.frac (227336390183747717039) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (227336390183747717039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172986031693747717038 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082P08AtanShifted.lo = N3.frac (384467051171881762278972278196862442864719311175621547393728943742289098268619193331833696021460555817537913845013539843756853208632762709068404578175815022774937329865989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f68df1687fb89fff
  have hBridge24 : q11EdgeS003G014082P08AtanShifted.hi = N3.frac (384467051173371816555313706254898520091240614541464107576995421340038798661341420152257895957415284528685493853583801689721821409994646947463015993493780515449949251900924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08415bffe9a3063a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (384467051173371816555313706254898520091240614541464107576995421340038798661341420152257895957415284528685493853583801689721821409994646947463015993493780515449949251900924087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2189018835322238953441682807952367975123140809228749954410535948290251996248069874582031653787016643414278597923955431022525869196642252542215180893018991056048375162781966153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P08AtanShifted.hi) = N3.frac (2189018835322238953441682807952367975123140809228749954410535948290251996248069874582031653787016643414278597923955431022525869196642252542215180893018991056048375162781966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (384467051171881762278972278196862442864719311175621547393728943742289098268619193331833696021460555817537913845013539843756853208632762709068404578175815022774937329865989961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2189018835323729007726215896006664147379370119810903581472224572608224466276474038051116428548474070199021561338571268021760931325033355858310358492843034744839341725109313719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P08AtanShifted.lo) = N3.frac (2189018835323729007726215896006664147379370119810903581472224572608224466276474038051116428548474070199021561338571268021760931325033355858310358492843034744839341725109313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082P08AtanPositive.lo = N3.frac (2189018835322238953441682807952367975123140809228749954410535948290251996248069874582031653787016643414278597923955431022525869196642252542215180893018991056048375162781966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15cfc15f98626add
  have hBridge46 : q11EdgeS003G014082P08AtanPositive.hi = N3.frac (2189018835323729007726215896006664147379370119810903581472224572608224466276474038051116428548474070199021561338571268021760931325033355858310358492843034744839341725109313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be72d90ff812d32c
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2189018835322238953441682807952367975123140809228749954410535948290251996248069874582031653787016643414278597923955431022525869196642252542215180893018991056048375162781966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2189018835322238953441682807952367975123140809228749954410535948290251996248069874582031653787016643414278597923955431022525869196642252542215180893018991056048375162781966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P08AtanShifted.hi) = q11EdgeS003G014082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2189018835323729007726215896006664147379370119810903581472224572608224466276474038051116428548474070199021561338571268021760931325033355858310358492843034744839341725109313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2189018835323729007726215896006664147379370119810903581472224572608224466276474038051116428548474070199021561338571268021760931325033355858310358492843034744839341725109313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P08AtanShifted.lo) = q11EdgeS003G014082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082P08AtanValue_exact : atanI q11EdgeS003G014082P08AtanArgument = q11EdgeS003G014082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082P08AtanArgument q11EdgeS003G014082P08AtanMagnitude q11EdgeS003G014082P08AtanPositive q11EdgeS003G014082P08AtanValue
    q11EdgeS003G014082P08AtanMagnitude_exact q11EdgeS003G014082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P08AtanArgument = N3.frac (227336390183747717039) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (227336390183747717039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227336390183747717039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P08AtanPositive.lo = N3.frac (2189018835322238953441682807952367975123140809228749954410535948290251996248069874582031653787016643414278597923955431022525869196642252542215180893018991056048375162781966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15cfc15f98626add
  have hBridge10 : q11EdgeS003G014082P08AtanPositive.hi = N3.frac (2189018835323729007726215896006664147379370119810903581472224572608224466276474038051116428548474070199021561338571268021760931325033355858310358492843034744839341725109313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be72d90ff812d32c
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1469086646635 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2189018835322238953441682807952367975123140809228749954410535948290251996248069874582031653787016643414278597923955431022525869196642252542215180893018991056048375162781966153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1514707499465936736621246709295872174750308660398780544523929562096954283254542135596226835749523185960481723674650036087158344814750874751740890795979345430328577462766665728 rfl
  have hInt13 : (2189018835322238953441682807952367975123140809228749954410535948290251996248069874582031653787016643414278597923955431022525869196642252542215180893018991056048375162781966153 : Int) * 1099511627776 < ((1469086646635 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 123624499786082269320354733966341200934120683645773382612457767635160681845997479122849845459591844693537061731193779452954892086464764471450037262503342569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G014082P08AtanPositive.lo) = N3.frac (1469086646635) 1099511627776 := root129_rdn_cert (1469086646635 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1469086646637 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2189018835323729007726215896006664147379370119810903581472224572608224466276474038051116428548474070199021561338571268021760931325033355858310358492843034744839341725109313719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1514707512075496437390770293486438633171875982653929908503590565250874049662998271785527584757485821072737067006436648186838218949935418454896970182591867779257458715938258943 rfl
  have hInt17 : (2189018835323729007726215896006664147379370119810903581472224572608224466276474038051116428548474070199021561338571268021760931325033355858310358492843034744839341725109313719 : Int) * 1099511627776 ≤ (1469086646637 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 123624487176522568550831149775774742512553361390624018632796764481240915437541342933549096451629209581281718399407167353275017951280220768293957875890820220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G014082P08AtanPositive.hi) = N3.frac (1469086646637) 1099511627776 := root129_rup_cert (1469086646637 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082P08AtanValue.lo = N3.frac (1469086646635) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G014082P08AtanValue.hi = N3.frac (1469086646637) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1469086646635 : Int) * 1099511627776 = (1469086646635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082P08AtanPositive.lo) = q11EdgeS003G014082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1469086646637 : Int) * 1099511627776 = (1469086646637 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082P08AtanPositive.hi) = q11EdgeS003G014082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082P08 : EV := ⟨⟨((-331923817539 : Rat) / 549755813888), ((-331923817527 : Rat) / 549755813888)⟩, ⟨((312087211159 : Rat) / 2199023255552), ((312087211199 : Rat) / 2199023255552)⟩, ⟨((1469086646635 : Rat) / 1099511627776), ((1469086646637 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G014082P08AtU_exact : edge q11EdgeS003G014082P08U q11EdgeS003G014082Y = q11EdgeS003G014082P08 := by
  refine q11Edge082_exact q11EdgeS003G014082P08U q11EdgeS003G014082Y q11EdgeS003G014082P08LogArgument q11EdgeS003G014082P08AtanArgument q11EdgeS003G014082P08LogValue q11EdgeS003G014082P08AtanValue q11EdgeS003G014082P08
    q11EdgeS003G014082P08LogArgument_exact q11EdgeS003G014082P08AtanArgument_exact q11EdgeS003G014082P08LogValue_exact q11EdgeS003G014082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P08U = N3.frac (227336390183747717039) (202816461802779805000) := rfl
  have hBridge5 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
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
  have hInt17 : 0 < (202816461802779805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202816461802779804999 rfl
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (227336390183747717039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227336390183747717039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082P08LogValue.lo = N3.frac (312087211159) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G014082P08LogValue.hi = N3.frac (312087211199) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (312087211159 : Int) * (2199023255552 : Int) = (312087211159 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.lo) = N3.frac (312087211159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (312087211199 : Int) * (2199023255552 : Int) = (312087211199 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.hi) = N3.frac (312087211199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082P08AtanValue.lo = N3.frac (1469086646635) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G014082P08AtanValue.hi = N3.frac (1469086646637) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((312087211159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1886936044393 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1886936044393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227336390183747717039 : Int) * (-1886936044393 : Int) * (445998116113086701754499727360000 : Int) = (-428969228839904551625814906512327 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.lo) - (1 : Rat))) = N3.frac (-428969228839904551625814906512327) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (1469086646635 : Int) * (348436028213348985745702912 : Int) = (124758415464819065908046875 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082P08AtanValue.lo) = N3.frac (124758415464819065908046875) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-428969228839904551625814906512327 : Int) * 348436028213348985745702912 + (124758415464819065908046875 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (-269278457044936147263514906512327 : Int) * 445998116113086701754499727360000 * 348436028213348985745702912 := rfl
  have hBridge57 : ((q11EdgeS003G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P08AtanValue.lo)) = N3.frac (-269278457044936147263514906512327) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((312087211199 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1886936044353 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1886936044353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227336390183747717039 : Int) * (-1886936044353 : Int) * (445998116113086701754499727360000 : Int) = (-428969228830811096018464997830767 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.hi) - (1 : Rat))) = N3.frac (-428969228830811096018464997830767) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (1469086646637 : Int) * (348436028213348985745702912 : Int) = (124758415464988910778328125 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082P08AtanValue.hi) = N3.frac (124758415464988910778328125) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-428969228830811096018464997830767 : Int) * 348436028213348985745702912 + (124758415464988910778328125 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (-269278457035625290222204997830767 : Int) * 445998116113086701754499727360000 * 348436028213348985745702912 := rfl
  have hBridge77 : ((q11EdgeS003G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P08AtanValue.hi)) = N3.frac (-269278457035625290222204997830767) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-663847635078 : Int) * 445998116113086701754499727360000 ≤ (-269278457044936147263514906512327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428414510806434478322649554485248 rfl
  have hInt80 : (-269278457044936147263514906512327 : Int) * 1099511627776 < ((-663847635078 : Int)+1) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17583605306652223431850172874751 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P08AtanValue.lo))) = N3.frac (-663847635078) 1099511627776 := root129_rdn_cert (-663847635078 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-663847635054 : Int)-1) * 445998116113086701754499727360000 < (-269278457035625290222204997830767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407853421685729307709105460215807 rfl
  have hInt84 : (-269278457035625290222204997830767 : Int) * 1099511627776 ≤ (-663847635054 : Int) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38144694427357394045394267144192 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P08AtanValue.hi))) = N3.frac (-663847635054) 1099511627776 := root129_rup_cert (-663847635054 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082P08.g.lo = N3.frac (-331923817539) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-663847635078 : Int) * 549755813888 = (-331923817539 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P08AtanValue.lo))) = q11EdgeS003G014082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082P08.g.hi = N3.frac (-331923817527) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-663847635054 : Int) * 549755813888 = (-331923817527 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P08AtanValue.hi))) = q11EdgeS003G014082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082P08.l.lo = N3.frac (312087211159) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (312087211159 : Int) * 2199023255552 = (312087211159 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.lo) = q11EdgeS003G014082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082P08.l.hi = N3.frac (312087211199) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (312087211199 : Int) * 2199023255552 = (312087211199 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P08LogValue.hi) = q11EdgeS003G014082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082P08.a.lo = N3.frac (1469086646635) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1469086646635 : Int) * 1099511627776 = (1469086646635 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G014082P08AtanValue.lo = q11EdgeS003G014082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082P08.a.hi = N3.frac (1469086646637) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1469086646637 : Int) * 1099511627776 = (1469086646637 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G014082P08AtanValue.hi = q11EdgeS003G014082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082P08_exact : edge (q11EdgeS003G014082X - pinnedEdge 8) q11EdgeS003G014082Y = q11EdgeS003G014082P08 := by
  rw [q11EdgeS003G014082P08U_exact]
  exact q11EdgeS003G014082P08AtU_exact

end Li2Lean.P0.Q11Data
end
