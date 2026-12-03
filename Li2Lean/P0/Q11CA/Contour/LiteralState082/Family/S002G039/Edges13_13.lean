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
def q11EdgeS002G039082F04U : Rat := ((8678933759718633840781 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082F04LogArgument : Rat := ((75393113132264498277075163248673651658689961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082F04AtanArgument : Rat := ((8678933759718633840781 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082F04U_exact : q11EdgeS002G039082X + frequencyEdge 4 = q11EdgeS002G039082F04U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 2 + (9 : Int) * 1260559970508674845000) * (1260559970508674845000 : Int) = (8678933759718633840781 : Int) * 1260559970508674845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G039082X + frequencyEdge 4) = N3.frac (8678933759718633840781) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082F04U = N3.frac (8678933759718633840781) (1260559970508674845000) := rfl
  have hInt9 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8678933759718633840781 : Int) * 1260559970508674845000 = (8678933759718633840781 : Int) * 1260559970508674845000 := rfl
  have hBridge12 : (q11EdgeS002G039082X + frequencyEdge 4) = q11EdgeS002G039082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082F04LogArgument_exact : q11EdgeS002G039082F04U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082F04LogArgument := by
  have hBridge1 : q11EdgeS002G039082F04U = N3.frac (8678933759718633840781) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8678933759718633840781 : Int) * (8678933759718633840781 : Int) * (1589011439248831194964659397935774025000000 : Int) = (75323891205583821083744538248673651658689961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082F04U * q11EdgeS002G039082F04U) = N3.frac (75323891205583821083744538248673651658689961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04U ^ 2) = (q11EdgeS002G039082F04U * q11EdgeS002G039082F04U) := pow_two q11EdgeS002G039082F04U
  have hBridge8 : (q11EdgeS002G039082F04U ^ 2) = N3.frac (75323891205583821083744538248673651658689961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((75323891205583821083744538248673651658689961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (75393113132264498277075163248673651658689961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082F04U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (75393113132264498277075163248673651658689961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082F04LogArgument = N3.frac (75393113132264498277075163248673651658689961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75393113132264498277075163248673651658689961 : Int) * 1589011439248831194964659397935774025000000 = (75393113132264498277075163248673651658689961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082F04U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082F04AtanArgument_exact : q11EdgeS002G039082F04U / q11EdgeS002G039082Y = q11EdgeS002G039082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G039082F04U = N3.frac (8678933759718633840781) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8678933759718633840781 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (8678933759718633840781 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082F04U / q11EdgeS002G039082Y) = N3.frac (8678933759718633840781) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082F04AtanArgument = N3.frac (8678933759718633840781) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8678933759718633840781 : Int) * 263100601825000000000 = (8678933759718633840781 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082F04U / q11EdgeS002G039082Y) = q11EdgeS002G039082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082F04LogK : Int := 6
def q11EdgeS002G039082F04LogDown : Rat := ((815125548497 : Rat) / 1099511627776)
def q11EdgeS002G039082F04LogUp : Rat := ((407562774249 : Rat) / 549755813888)
def q11EdgeS002G039082F04LogY : Rat := ((-284386079279 : Rat) / 1914637176273)
theorem q11EdgeS002G039082F04LogK_exact : logRed q11EdgeS002G039082F04LogArgument = q11EdgeS002G039082F04LogK := by
  have hBridge1 : q11EdgeS002G039082F04LogArgument = N3.frac (75393113132264498277075163248673651658689961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-653713286827234380766259635915015664864359 : Int) * 75393113132264498277075163248673651658689961 + (31016441148547512080756904382801258246485228 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082F04LogArgument.num = (75393113132264498277075163248673651658689961 : Int) ∧ q11EdgeS002G039082F04LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (-653713286827234380766259635915015664864359) (31016441148547512080756904382801258246485228) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 75393113132264498277075163248673651658689961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75393113132264498277075163248673651658689961 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75393113132264498277075163248673651658689961 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1589011439248831194964659397935774025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1589011439248831194964659397935774025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1589011439248831194964659397935774025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50848366055962598238869100733944768800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75393113132264498277075163248673651658689961 : Int) * 1 * (50848366055962598238869100733944768800000000 : Int) = (75393113132264498277075163248673651658689961 : Int) * 1589011439248831194964659397935774025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082F04LogArgument / pow2z (5 : Int)) = N3.frac (75393113132264498277075163248673651658689961) (50848366055962598238869100733944768800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50848366055962598238869100733944768800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50848366055962598238869100733944768799999999 rfl
  have hInt41 : (4 : Int) * 50848366055962598238869100733944768800000000 < (75393113132264498277075163248673651658689961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22785875172943101875749086810241879776069882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G039082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G039082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75393113132264498277075163248673651658689961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G039082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G039082F04LogDown_exact : rdn (q11EdgeS002G039082F04LogArgument / pow2z q11EdgeS002G039082F04LogK) = q11EdgeS002G039082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G039082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F04LogArgument = N3.frac (75393113132264498277075163248673651658689961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101696732111925196477738201467889537600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75393113132264498277075163248673651658689961 : Int) * 1 * (101696732111925196477738201467889537600000000 : Int) = (75393113132264498277075163248673651658689961 : Int) * 1589011439248831194964659397935774025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F04LogArgument / pow2z q11EdgeS002G039082F04LogK) = N3.frac (75393113132264498277075163248673651658689961) (101696732111925196477738201467889537600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101696732111925196477738201467889537600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815125548497 : Int) * 101696732111925196477738201467889537600000000 ≤ (75393113132264498277075163248673651658689961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70761512052016286366349139040496407619956736 rfl
  have hInt18 : (75393113132264498277075163248673651658689961 : Int) * 1099511627776 < ((815125548497 : Int)+1) * 101696732111925196477738201467889537600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30935220059908910111389062427393129980043263 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082F04LogArgument / pow2z q11EdgeS002G039082F04LogK)) = N3.frac (815125548497) 1099511627776 := root129_rdn_cert (815125548497 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082F04LogDown = N3.frac (815125548497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815125548497 : Int) * 1099511627776 = (815125548497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082F04LogArgument / pow2z q11EdgeS002G039082F04LogK)) = q11EdgeS002G039082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082F04LogUp_exact : rup (q11EdgeS002G039082F04LogArgument / pow2z q11EdgeS002G039082F04LogK) = q11EdgeS002G039082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G039082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F04LogArgument = N3.frac (75393113132264498277075163248673651658689961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101696732111925196477738201467889537600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75393113132264498277075163248673651658689961 : Int) * 1 * (101696732111925196477738201467889537600000000 : Int) = (75393113132264498277075163248673651658689961 : Int) * 1589011439248831194964659397935774025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F04LogArgument / pow2z q11EdgeS002G039082F04LogK) = N3.frac (75393113132264498277075163248673651658689961) (101696732111925196477738201467889537600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101696732111925196477738201467889537600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815125548498 : Int)-1) * 101696732111925196477738201467889537600000000 < (75393113132264498277075163248673651658689961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70761512052016286366349139040496407619956735 rfl
  have hInt18 : (75393113132264498277075163248673651658689961 : Int) * 1099511627776 ≤ (815125548498 : Int) * 101696732111925196477738201467889537600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30935220059908910111389062427393129980043264 rfl
  have hBridge19 : (rup (q11EdgeS002G039082F04LogArgument / pow2z q11EdgeS002G039082F04LogK)) = N3.frac (815125548498) 1099511627776 := root129_rup_cert (815125548498 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082F04LogUp = N3.frac (407562774249) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815125548498 : Int) * 549755813888 = (407562774249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082F04LogArgument / pow2z q11EdgeS002G039082F04LogK)) = q11EdgeS002G039082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082F04LogY_exact : logCoordinate q11EdgeS002G039082F04LogDown = q11EdgeS002G039082F04LogY := by
  have hBridge1 : q11EdgeS002G039082F04LogDown = N3.frac (815125548497) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((815125548497 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-284386079279 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082F04LogDown - (1 : Rat)) = N3.frac (-284386079279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((815125548497 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1914637176273 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082F04LogDown + (1 : Rat)) = N3.frac (1914637176273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-284386079279 : Int) * 1099511627776 * (1914637176273 : Int) = (-284386079279 : Int) * 1099511627776 * (1914637176273 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082F04LogDown - (1 : Rat)) / (q11EdgeS002G039082F04LogDown + (1 : Rat))) = N3.frac (-284386079279) (1914637176273) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082F04LogDown = ((q11EdgeS002G039082F04LogDown - (1 : Rat)) / (q11EdgeS002G039082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082F04LogDown = N3.frac (-284386079279) (1914637176273) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt23 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-284386079279 : Int) * 1914637176273 = (-284386079279 : Int) * 1914637176273 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082F04LogDown = q11EdgeS002G039082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082F04LogH0 : Rat := ((85591195676387410975643273386557845462755519732546510359604717601363478965926790735095380661245425224559223658388669550540676 : Rat) / 84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955)
def q11EdgeS002G039082F04LogH1 : Rat := ((7829106321904485671729336154212693403784232130832279628277023702931045575351595936778725301966894681 : Rat) / 23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395)
def q11EdgeS002G039082F04LogH2 : Rat := ((1284684712489901239007409363875426213070788437862043721565848411444398393376 : Rat) / 6322056875578852596901953591344826454210887882204540538582287366127848055755)
def q11EdgeS002G039082F04LogH3 : Rat := ((50134717908932701421920695913191881248055737499645 : Rat) / 344917650923686582683407207462011853756598818255919)
def q11EdgeS002G039082F04LogH4 : Rat := ((1520447024563787062011644 : Rat) / 13441396894811038538625273)
def q11EdgeS002G039082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082F04LogP1 : Rat := ((80875442087681673159841 : Rat) / 3665835516766646874170529)
def q11EdgeS002G039082F04LogP2 : Rat := ((6540837132877952151891430857553181613535145281 : Rat) / 13438350035987788935717163927091370925581772139841)
def q11EdgeS002G039082F04LogP3 : Rat := ((528993094745028656015826704265188123365493907184848286825206269860321 : Rat) / 49262780848666383871963274737751894448396528952243173027913927528268945889)
def q11EdgeS002G039082F04LogP4 : Rat := ((42782550398835069495192349952399700004608533844750411980069463474476018462752216977776568961 : Rat) / 180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281)
def q11EdgeS002G039082F04LogP5 : Rat := ((3460057677144308131539479960128931742349033681509853354591684097331587526535979292974308028139586262645136312295201 : Rat) / 662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649)
def q11EdgeS002G039082F04LogP6 : Rat := ((279833694287922864284015460798878756157788264443933419164730181697540725363101862096329497350319416781469858969526980336396926844850223041 : Rat) / 2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321)
theorem q11EdgeS002G039082F04LogH6_exact : hsum (q11EdgeS002G039082F04LogY ^ 2) 6 0 = q11EdgeS002G039082F04LogH6 := by
  have hBridge1 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt2 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge6 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge8 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082F04LogH5_exact : hsum (q11EdgeS002G039082F04LogY ^ 2) 5 1 = q11EdgeS002G039082F04LogH5 := by
  have hBridge1 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt2 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge6 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge8 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80875442087681673159841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3665835516766646874170529 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH6)) = q11EdgeS002G039082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 5 0 q11EdgeS002G039082F04LogH6 q11EdgeS002G039082F04LogH5 q11EdgeS002G039082F04LogH6_exact hBridge32
theorem q11EdgeS002G039082F04LogH4_exact : hsum (q11EdgeS002G039082F04LogY ^ 2) 4 2 = q11EdgeS002G039082F04LogH4 := by
  have hBridge1 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt2 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge6 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge8 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F04LogH4 = N3.frac (1520447024563787062011644) (13441396894811038538625273) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40324190684433115615875819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80875442087681673159841 : Int) * (1 : Int) * (40324190684433115615875819 : Int) = (80875442087681673159841 : Int) * 3665835516766646874170529 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH5) = N3.frac (80875442087681673159841) (40324190684433115615875819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40324190684433115615875819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13441396894811038538625273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40324190684433115615875819 + (80875442087681673159841 : Int) * 9) * (13441396894811038538625273 : Int) = (1520447024563787062011644 : Int) * 9 * 40324190684433115615875819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH5)) = N3.frac (1520447024563787062011644) (13441396894811038538625273) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13441396894811038538625273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13441396894811038538625273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1520447024563787062011644 : Int) * 13441396894811038538625273 = (1520447024563787062011644 : Int) * 13441396894811038538625273 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH5)) = q11EdgeS002G039082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 4 1 q11EdgeS002G039082F04LogH5 q11EdgeS002G039082F04LogH4 q11EdgeS002G039082F04LogH5_exact hBridge32
theorem q11EdgeS002G039082F04LogH3_exact : hsum (q11EdgeS002G039082F04LogY ^ 2) 3 3 = q11EdgeS002G039082F04LogH3 := by
  have hBridge1 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt2 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge6 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge8 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F04LogH3 = N3.frac (50134717908932701421920695913191881248055737499645) (344917650923686582683407207462011853756598818255919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F04LogH4 = N3.frac (1520447024563787062011644) (13441396894811038538625273) := rfl
  have hInt19 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13441396894811038538625273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49273950131955226097629601066001693393799831179417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80875442087681673159841 : Int) * (1520447024563787062011644 : Int) * (49273950131955226097629601066001693393799831179417 : Int) = (122966825282496474898727835312883979179415188604 : Int) * 3665835516766646874170529 * 13441396894811038538625273 := rfl
  have hBridge23 : ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH4) = N3.frac (122966825282496474898727835312883979179415188604) (49273950131955226097629601066001693393799831179417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49273950131955226097629601066001693393799831179417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (344917650923686582683407207462011853756598818255919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49273950131955226097629601066001693393799831179417 + (122966825282496474898727835312883979179415188604 : Int) * 7) * (344917650923686582683407207462011853756598818255919 : Int) = (50134717908932701421920695913191881248055737499645 : Int) * 7 * 49273950131955226097629601066001693393799831179417 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH4)) = N3.frac (50134717908932701421920695913191881248055737499645) (344917650923686582683407207462011853756598818255919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (344917650923686582683407207462011853756598818255919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (344917650923686582683407207462011853756598818255919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50134717908932701421920695913191881248055737499645 : Int) * 344917650923686582683407207462011853756598818255919 = (50134717908932701421920695913191881248055737499645 : Int) * 344917650923686582683407207462011853756598818255919 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH4)) = q11EdgeS002G039082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 3 2 q11EdgeS002G039082F04LogH4 q11EdgeS002G039082F04LogH3 q11EdgeS002G039082F04LogH4_exact hBridge32
theorem q11EdgeS002G039082F04LogH2_exact : hsum (q11EdgeS002G039082F04LogY ^ 2) 2 4 = q11EdgeS002G039082F04LogH2 := by
  have hBridge1 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt2 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge6 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge8 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F04LogH2 = N3.frac (1284684712489901239007409363875426213070788437862043721565848411444398393376) (6322056875578852596901953591344826454210887882204540538582287366127848055755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F04LogH3 = N3.frac (50134717908932701421920695913191881248055737499645) (344917650923686582683407207462011853756598818255919) := rfl
  have hInt19 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (344917650923686582683407207462011853756598818255919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1264411375115770519380390718268965290842177576440908107716457473225569611151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80875442087681673159841 : Int) * (50134717908932701421920695913191881248055737499645 : Int) * (1264411375115770519380390718268965290842177576440908107716457473225569611151 : Int) = (4054667474826143925403729121292184445722172284227122769878187643765756445 : Int) * 3665835516766646874170529 * 344917650923686582683407207462011853756598818255919 := rfl
  have hBridge23 : ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH3) = N3.frac (4054667474826143925403729121292184445722172284227122769878187643765756445) (1264411375115770519380390718268965290842177576440908107716457473225569611151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1264411375115770519380390718268965290842177576440908107716457473225569611151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6322056875578852596901953591344826454210887882204540538582287366127848055755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1264411375115770519380390718268965290842177576440908107716457473225569611151 + (4054667474826143925403729121292184445722172284227122769878187643765756445 : Int) * 5) * (6322056875578852596901953591344826454210887882204540538582287366127848055755 : Int) = (1284684712489901239007409363875426213070788437862043721565848411444398393376 : Int) * 5 * 1264411375115770519380390718268965290842177576440908107716457473225569611151 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH3)) = N3.frac (1284684712489901239007409363875426213070788437862043721565848411444398393376) (6322056875578852596901953591344826454210887882204540538582287366127848055755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6322056875578852596901953591344826454210887882204540538582287366127848055755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6322056875578852596901953591344826454210887882204540538582287366127848055755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1284684712489901239007409363875426213070788437862043721565848411444398393376 : Int) * 6322056875578852596901953591344826454210887882204540538582287366127848055755 = (1284684712489901239007409363875426213070788437862043721565848411444398393376 : Int) * 6322056875578852596901953591344826454210887882204540538582287366127848055755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH3)) = q11EdgeS002G039082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 2 3 q11EdgeS002G039082F04LogH3 q11EdgeS002G039082F04LogH2 q11EdgeS002G039082F04LogH3_exact hBridge32
theorem q11EdgeS002G039082F04LogH1_exact : hsum (q11EdgeS002G039082F04LogY ^ 2) 1 5 = q11EdgeS002G039082F04LogH1 := by
  have hBridge1 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt2 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge6 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge8 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F04LogH1 = N3.frac (7829106321904485671729336154212693403784232130832279628277023702931045575351595936778725301966894681) (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F04LogH2 = N3.frac (1284684712489901239007409363875426213070788437862043721565848411444398393376) (6322056875578852596901953591344826454210887882204540538582287366127848055755) := rfl
  have hInt19 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6322056875578852596901953591344826454210887882204540538582287366127848055755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80875442087681673159841 : Int) * (1284684712489901239007409363875426213070788437862043721565848411444398393376 : Int) * (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 : Int) = (103899444065906988315055698948404744285132646281895519989211353782910277367017845735403881643613216 : Int) * 3665835516766646874170529 * 6322056875578852596901953591344826454210887882204540538582287366127848055755 := rfl
  have hBridge23 : ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH2) = N3.frac (103899444065906988315055698948404744285132646281895519989211353782910277367017845735403881643613216) (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 + (103899444065906988315055698948404744285132646281895519989211353782910277367017845735403881643613216 : Int) * 3) * (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 : Int) = (7829106321904485671729336154212693403784232130832279628277023702931045575351595936778725301966894681 : Int) * 3 * 23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH2)) = N3.frac (7829106321904485671729336154212693403784232130832279628277023702931045575351595936778725301966894681) (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7829106321904485671729336154212693403784232130832279628277023702931045575351595936778725301966894681 : Int) * 23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 = (7829106321904485671729336154212693403784232130832279628277023702931045575351595936778725301966894681 : Int) * 23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH2)) = q11EdgeS002G039082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 1 4 q11EdgeS002G039082F04LogH2 q11EdgeS002G039082F04LogH1 q11EdgeS002G039082F04LogH2_exact hBridge32
theorem q11EdgeS002G039082F04LogH0_exact : hsum (q11EdgeS002G039082F04LogY ^ 2) 0 6 = q11EdgeS002G039082F04LogH0 := by
  have hBridge1 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt2 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge6 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge8 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082F04LogH0 = N3.frac (85591195676387410975643273386557845462755519732546510359604717601363478965926790735095380661245425224559223658388669550540676) (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082F04LogH1 = N3.frac (7829106321904485671729336154212693403784232130832279628277023702931045575351595936778725301966894681) (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395) := rfl
  have hInt19 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80875442087681673159841 : Int) * (7829106321904485671729336154212693403784232130832279628277023702931045575351595936778725301966894681 : Int) * (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 : Int) = (633182434935488702134650999339823632477178021917039573410504598654534960225781452178660215759691388107859749236571725705721 : Int) * 3665835516766646874170529 * 23175620633515736050242841365792865978497298453651152324863437047444405893953734273129964260969844395 := rfl
  have hBridge23 : ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH1) = N3.frac (633182434935488702134650999339823632477178021917039573410504598654534960225781452178660215759691388107859749236571725705721) (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 + (633182434935488702134650999339823632477178021917039573410504598654534960225781452178660215759691388107859749236571725705721 : Int) * 1) * (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 : Int) = (85591195676387410975643273386557845462755519732546510359604717601363478965926790735095380661245425224559223658388669550540676 : Int) * 1 * 84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH1)) = N3.frac (85591195676387410975643273386557845462755519732546510359604717601363478965926790735095380661245425224559223658388669550540676) (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85591195676387410975643273386557845462755519732546510359604717601363478965926790735095380661245425224559223658388669550540676 : Int) * 84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 = (85591195676387410975643273386557845462755519732546510359604717601363478965926790735095380661245425224559223658388669550540676 : Int) * 84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082F04LogY ^ 2) * q11EdgeS002G039082F04LogH1)) = q11EdgeS002G039082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 0 5 q11EdgeS002G039082F04LogH1 q11EdgeS002G039082F04LogH0 q11EdgeS002G039082F04LogH1_exact hBridge32
theorem q11EdgeS002G039082F04LogP0_exact : (q11EdgeS002G039082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082F04LogP0 := by
  have hBridge1 : q11EdgeS002G039082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082F04LogP1_exact : (q11EdgeS002G039082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082F04LogP1 := by
  have hBridge1 : q11EdgeS002G039082F04LogP1 = N3.frac (80875442087681673159841) (3665835516766646874170529) := rfl
  have hBridge2 : q11EdgeS002G039082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt4 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge8 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge10 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80875442087681673159841 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1 * 3665835516766646874170529 := rfl
  have hBridge15 : (q11EdgeS002G039082F04LogP0 * (q11EdgeS002G039082F04LogY ^ 2)) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80875442087681673159841 : Int) * 3665835516766646874170529 = (80875442087681673159841 : Int) * 3665835516766646874170529 := rfl
  have hBridge19 : (q11EdgeS002G039082F04LogP0 * (q11EdgeS002G039082F04LogY ^ 2)) = q11EdgeS002G039082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 0 q11EdgeS002G039082F04LogP0 q11EdgeS002G039082F04LogP1 q11EdgeS002G039082F04LogP0_exact hBridge19
theorem q11EdgeS002G039082F04LogP2_exact : (q11EdgeS002G039082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082F04LogP2 := by
  have hBridge1 : q11EdgeS002G039082F04LogP2 = N3.frac (6540837132877952151891430857553181613535145281) (13438350035987788935717163927091370925581772139841) := rfl
  have hBridge2 : q11EdgeS002G039082F04LogP1 = N3.frac (80875442087681673159841) (3665835516766646874170529) := rfl
  have hBridge3 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt4 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge8 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge10 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge9.trans hBridge8
  have hInt11 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13438350035987788935717163927091370925581772139841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80875442087681673159841 : Int) * (80875442087681673159841 : Int) * (13438350035987788935717163927091370925581772139841 : Int) = (6540837132877952151891430857553181613535145281 : Int) * 3665835516766646874170529 * 3665835516766646874170529 := rfl
  have hBridge15 : (q11EdgeS002G039082F04LogP1 * (q11EdgeS002G039082F04LogY ^ 2)) = N3.frac (6540837132877952151891430857553181613535145281) (13438350035987788935717163927091370925581772139841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13438350035987788935717163927091370925581772139841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13438350035987788935717163927091370925581772139841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6540837132877952151891430857553181613535145281 : Int) * 13438350035987788935717163927091370925581772139841 = (6540837132877952151891430857553181613535145281 : Int) * 13438350035987788935717163927091370925581772139841 := rfl
  have hBridge19 : (q11EdgeS002G039082F04LogP1 * (q11EdgeS002G039082F04LogY ^ 2)) = q11EdgeS002G039082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 1 q11EdgeS002G039082F04LogP1 q11EdgeS002G039082F04LogP2 q11EdgeS002G039082F04LogP1_exact hBridge19
theorem q11EdgeS002G039082F04LogP3_exact : (q11EdgeS002G039082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082F04LogP3 := by
  have hBridge1 : q11EdgeS002G039082F04LogP3 = N3.frac (528993094745028656015826704265188123365493907184848286825206269860321) (49262780848666383871963274737751894448396528952243173027913927528268945889) := rfl
  have hBridge2 : q11EdgeS002G039082F04LogP2 = N3.frac (6540837132877952151891430857553181613535145281) (13438350035987788935717163927091370925581772139841) := rfl
  have hBridge3 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt4 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge8 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge10 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge9.trans hBridge8
  have hInt11 : (13438350035987788935717163927091370925581772139841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49262780848666383871963274737751894448396528952243173027913927528268945889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6540837132877952151891430857553181613535145281 : Int) * (80875442087681673159841 : Int) * (49262780848666383871963274737751894448396528952243173027913927528268945889 : Int) = (528993094745028656015826704265188123365493907184848286825206269860321 : Int) * 13438350035987788935717163927091370925581772139841 * 3665835516766646874170529 := rfl
  have hBridge15 : (q11EdgeS002G039082F04LogP2 * (q11EdgeS002G039082F04LogY ^ 2)) = N3.frac (528993094745028656015826704265188123365493907184848286825206269860321) (49262780848666383871963274737751894448396528952243173027913927528268945889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49262780848666383871963274737751894448396528952243173027913927528268945889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49262780848666383871963274737751894448396528952243173027913927528268945889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (528993094745028656015826704265188123365493907184848286825206269860321 : Int) * 49262780848666383871963274737751894448396528952243173027913927528268945889 = (528993094745028656015826704265188123365493907184848286825206269860321 : Int) * 49262780848666383871963274737751894448396528952243173027913927528268945889 := rfl
  have hBridge19 : (q11EdgeS002G039082F04LogP2 * (q11EdgeS002G039082F04LogY ^ 2)) = q11EdgeS002G039082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 2 q11EdgeS002G039082F04LogP2 q11EdgeS002G039082F04LogP3 q11EdgeS002G039082F04LogP2_exact hBridge19
theorem q11EdgeS002G039082F04LogP4_exact : (q11EdgeS002G039082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082F04LogP4 := by
  have hBridge1 : q11EdgeS002G039082F04LogP4 = N3.frac (42782550398835069495192349952399700004608533844750411980069463474476018462752216977776568961) (180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281) := rfl
  have hBridge2 : q11EdgeS002G039082F04LogP3 = N3.frac (528993094745028656015826704265188123365493907184848286825206269860321) (49262780848666383871963274737751894448396528952243173027913927528268945889) := rfl
  have hBridge3 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt4 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge8 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge10 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge9.trans hBridge8
  have hInt11 : (49262780848666383871963274737751894448396528952243173027913927528268945889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (528993094745028656015826704265188123365493907184848286825206269860321 : Int) * (80875442087681673159841 : Int) * (180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281 : Int) = (42782550398835069495192349952399700004608533844750411980069463474476018462752216977776568961 : Int) * 49262780848666383871963274737751894448396528952243173027913927528268945889 * 3665835516766646874170529 := rfl
  have hBridge15 : (q11EdgeS002G039082F04LogP3 * (q11EdgeS002G039082F04LogY ^ 2)) = N3.frac (42782550398835069495192349952399700004608533844750411980069463474476018462752216977776568961) (180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42782550398835069495192349952399700004608533844750411980069463474476018462752216977776568961 : Int) * 180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281 = (42782550398835069495192349952399700004608533844750411980069463474476018462752216977776568961 : Int) * 180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281 := rfl
  have hBridge19 : (q11EdgeS002G039082F04LogP3 * (q11EdgeS002G039082F04LogY ^ 2)) = q11EdgeS002G039082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 3 q11EdgeS002G039082F04LogP3 q11EdgeS002G039082F04LogP4 q11EdgeS002G039082F04LogP3_exact hBridge19
theorem q11EdgeS002G039082F04LogP5_exact : (q11EdgeS002G039082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082F04LogP5 := by
  have hBridge1 : q11EdgeS002G039082F04LogP5 = N3.frac (3460057677144308131539479960128931742349033681509853354591684097331587526535979292974308028139586262645136312295201) (662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649) := rfl
  have hBridge2 : q11EdgeS002G039082F04LogP4 = N3.frac (42782550398835069495192349952399700004608533844750411980069463474476018462752216977776568961) (180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281) := rfl
  have hBridge3 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt4 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge8 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge10 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge9.trans hBridge8
  have hInt11 : (180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42782550398835069495192349952399700004608533844750411980069463474476018462752216977776568961 : Int) * (80875442087681673159841 : Int) * (662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649 : Int) = (3460057677144308131539479960128931742349033681509853354591684097331587526535979292974308028139586262645136312295201 : Int) * 180589251689733008183710452200983371261017910028450537596338470499566799173665461868545176059505281 * 3665835516766646874170529 := rfl
  have hBridge15 : (q11EdgeS002G039082F04LogP4 * (q11EdgeS002G039082F04LogY ^ 2)) = N3.frac (3460057677144308131539479960128931742349033681509853354591684097331587526535979292974308028139586262645136312295201) (662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3460057677144308131539479960128931742349033681509853354591684097331587526535979292974308028139586262645136312295201 : Int) * 662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649 = (3460057677144308131539479960128931742349033681509853354591684097331587526535979292974308028139586262645136312295201 : Int) * 662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649 := rfl
  have hBridge19 : (q11EdgeS002G039082F04LogP4 * (q11EdgeS002G039082F04LogY ^ 2)) = q11EdgeS002G039082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 4 q11EdgeS002G039082F04LogP4 q11EdgeS002G039082F04LogP5 q11EdgeS002G039082F04LogP4_exact hBridge19
theorem q11EdgeS002G039082F04LogP6_exact : (q11EdgeS002G039082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082F04LogP6 := by
  have hBridge1 : q11EdgeS002G039082F04LogP6 = N3.frac (279833694287922864284015460798878756157788264443933419164730181697540725363101862096329497350319416781469858969526980336396926844850223041) (2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321) := rfl
  have hBridge2 : q11EdgeS002G039082F04LogP5 = N3.frac (3460057677144308131539479960128931742349033681509853354591684097331587526535979292974308028139586262645136312295201) (662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649) := rfl
  have hBridge3 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hInt4 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge8 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge10 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge9.trans hBridge8
  have hInt11 : (662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3460057677144308131539479960128931742349033681509853354591684097331587526535979292974308028139586262645136312295201 : Int) * (80875442087681673159841 : Int) * (2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321 : Int) = (279833694287922864284015460798878756157788264443933419164730181697540725363101862096329497350319416781469858969526980336396926844850223041 : Int) * 662010492790534459274093161458841728547623441901008863269045815605524239005462409996753665808979744180140497993392970063649 * 3665835516766646874170529 := rfl
  have hBridge15 : (q11EdgeS002G039082F04LogP5 * (q11EdgeS002G039082F04LogY ^ 2)) = N3.frac (279833694287922864284015460798878756157788264443933419164730181697540725363101862096329497350319416781469858969526980336396926844850223041) (2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (279833694287922864284015460798878756157788264443933419164730181697540725363101862096329497350319416781469858969526980336396926844850223041 : Int) * 2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321 = (279833694287922864284015460798878756157788264443933419164730181697540725363101862096329497350319416781469858969526980336396926844850223041 : Int) * 2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321 := rfl
  have hBridge19 : (q11EdgeS002G039082F04LogP5 * (q11EdgeS002G039082F04LogY ^ 2)) = q11EdgeS002G039082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04LogY ^ 2) 5 q11EdgeS002G039082F04LogP5 q11EdgeS002G039082F04LogP6 q11EdgeS002G039082F04LogP5_exact hBridge19
def q11EdgeS002G039082F04LogPositive : QI := ⟨((2121839653911 : Rat) / 549755813888), ((2121839653951 : Rat) / 549755813888)⟩
theorem q11EdgeS002G039082F04LogPositive_exact : logPos q11EdgeS002G039082F04LogArgument q11EdgeS002G039082F04LogK = q11EdgeS002G039082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082F04LogArgument q11EdgeS002G039082F04LogK q11EdgeS002G039082F04LogDown q11EdgeS002G039082F04LogUp q11EdgeS002G039082F04LogY q11EdgeS002G039082F04LogH0 q11EdgeS002G039082F04LogP6 q11EdgeS002G039082F04LogPositive
    q11EdgeS002G039082F04LogDown_exact q11EdgeS002G039082F04LogUp_exact q11EdgeS002G039082F04LogY_exact q11EdgeS002G039082F04LogH0_exact q11EdgeS002G039082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F04LogDown = N3.frac (815125548497) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082F04LogUp = N3.frac (407562774249) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G039082F04LogY = N3.frac (-284386079279) (1914637176273) := rfl
  have hBridge7 : q11EdgeS002G039082F04LogH0 = N3.frac (85591195676387410975643273386557845462755519732546510359604717601363478965926790735095380661245425224559223658388669550540676) (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955) := rfl
  have hBridge8 : q11EdgeS002G039082F04LogP6 = N3.frac (279833694287922864284015460798878756157788264443933419164730181697540725363101862096329497350319416781469858969526980336396926844850223041) (2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (815125548497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815125548496 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1914637176273 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914637176272 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-284386079279 : Int) * 1 < (0 : Int) * 1914637176273 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284386079278 rfl
  have hBridge16 : q11EdgeS002G039082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G039082F04LogY) = N3.frac (284386079279) (1914637176273) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-284386079279) (1914637176273))
  have hInt18 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-284386079279 : Int) * (85591195676387410975643273386557845462755519732546510359604717601363478965926790735095380661245425224559223658388669550540676 : Int) * (162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715 : Int) = (-24340944559209512286036842683332710252690621676454820771681342018883761047699305249700877612355624940787565757145212592195393982250252604 : Int) * 1914637176273 * 84958013241451922273508622387218021830278341710629470786194213002708944005701009282916720445485733836451363909152097824834955 := rfl
  have hBridge22 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogH0) = N3.frac (-24340944559209512286036842683332710252690621676454820771681342018883761047699305249700877612355624940787565757145212592195393982250252604) (162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24340944559209512286036842683332710252690621676454820771681342018883761047699305249700877612355624940787565757145212592195393982250252604 : Int) * (162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715 : Int) = (-48681889118419024572073685366665420505381243352909641543362684037767522095398610499401755224711249881575131514290425184390787964500505208 : Int) * 1 * 162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogH0)) = N3.frac (-48681889118419024572073685366665420505381243352909641543362684037767522095398610499401755224711249881575131514290425184390787964500505208) (162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4646482811397934974104063316978959494575968058924538786869461830909055059529423510622321627281854289635621775751170149377731437634523563628408355513890863583633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284386079279 : Int) * (279833694287922864284015460798878756157788264443933419164730181697540725363101862096329497350319416781469858969526980336396926844850223041 : Int) * (4646482811397934974104063316978959494575968058924538786869461830909055059529423510622321627281854289635621775751170149377731437634523563628408355513890863583633 : Int) = (79580807168700681134510778407211650622997682805448266193178495412880891522442252215479285568374158096788130331056849075076050526911538862618658467439 : Int) * 1914637176273 * 2426821576943731444394781057285385262955459234297087740192482754673362337086259309423214101327632865294984747295870595466782456893071396675210000321 := rfl
  have hBridge32 : ((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) = N3.frac (79580807168700681134510778407211650622997682805448266193178495412880891522442252215479285568374158096788130331056849075076050526911538862618658467439) (4646482811397934974104063316978959494575968058924538786869461830909055059529423510622321627281854289635621775751170149377731437634523563628408355513890863583633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1914637176273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-284386079279 : Int) * (-284386079279 : Int) * (3665835516766646874170529 : Int) = (80875442087681673159841 : Int) * 1914637176273 * 1914637176273 := rfl
  have hBridge37 : (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) = N3.frac (80875442087681673159841) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G039082F04LogY ^ 2) = (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogY) := pow_two q11EdgeS002G039082F04LogY
  have hBridge39 : (q11EdgeS002G039082F04LogY ^ 2) = N3.frac (80875442087681673159841) (3665835516766646874170529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3665835516766646874170529 - (80875442087681673159841 : Int) * 1) * (3665835516766646874170529 : Int) = (3584960074678965201010688 : Int) * 1 * 3665835516766646874170529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2)) = N3.frac (3584960074678965201010688) (3665835516766646874170529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4646482811397934974104063316978959494575968058924538786869461830909055059529423510622321627281854289635621775751170149377731437634523563628408355513890863583633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3665835516766646874170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4543972387838049119056972301098240557088163664993967375714362957923737666033597970675470149253167201710958438520254074188591291226444631825769917818667087691776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3584960074678965201010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (79580807168700681134510778407211650622997682805448266193178495412880891522442252215479285568374158096788130331056849075076050526911538862618658467439 : Int) * 3665835516766646874170529 * (4543972387838049119056972301098240557088163664993967375714362957923737666033597970675470149253167201710958438520254074188591291226444631825769917818667087691776 : Int) = (79580807168700681134510778407211650622997682805448266193178495412880891522442252215479285568374158096788130331056849075076050526911538862618658467439 : Int) * 4646482811397934974104063316978959494575968058924538786869461830909055059529423510622321627281854289635621775751170149377731437634523563628408355513890863583633 * (3584960074678965201010688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) / ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2))) = N3.frac (79580807168700681134510778407211650622997682805448266193178495412880891522442252215479285568374158096788130331056849075076050526911538862618658467439) (4543972387838049119056972301098240557088163664993967375714362957923737666033597970675470149253167201710958438520254074188591291226444631825769917818667087691776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4543972387838049119056972301098240557088163664993967375714362957923737666033597970675470149253167201710958438520254074188591291226444631825769917818667087691776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2271986193919024559528486150549120278544081832496983687857181478961868833016798985337735074626583600855479219260127037094295645613222315912884958909333543845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (79580807168700681134510778407211650622997682805448266193178495412880891522442252215479285568374158096788130331056849075076050526911538862618658467439 : Int) * (2271986193919024559528486150549120278544081832496983687857181478961868833016798985337735074626583600855479219260127037094295645613222315912884958909333543845888 : Int) = (79580807168700681134510778407211650622997682805448266193178495412880891522442252215479285568374158096788130331056849075076050526911538862618658467439 : Int) * 1 * 4543972387838049119056972301098240557088163664993967375714362957923737666033597970675470149253167201710958438520254074188591291226444631825769917818667087691776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) / ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2)))) = N3.frac (79580807168700681134510778407211650622997682805448266193178495412880891522442252215479285568374158096788130331056849075076050526911538862618658467439) (2271986193919024559528486150549120278544081832496983687857181478961868833016798985337735074626583600855479219260127037094295645613222315912884958909333543845888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G039082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G039082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G039082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G039082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((407562774249 : Int) * 1099511627776 - (815125548497 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G039082F04LogUp - q11EdgeS002G039082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815125548497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (815125548497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (815125548497 : Int) = (1 : Int) * 1099511627776 * (815125548497 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G039082F04LogUp - q11EdgeS002G039082F04LogDown) / q11EdgeS002G039082F04LogDown) = N3.frac (1) (815125548497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2271986193919024559528486150549120278544081832496983687857181478961868833016798985337735074626583600855479219260127037094295645613222315912884958909333543845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-48681889118419024572073685366665420505381243352909641543362684037767522095398610499401755224711249881575131514290425184390787964500505208 : Int) * 2271986193919024559528486150549120278544081832496983687857181478961868833016798985337735074626583600855479219260127037094295645613222315912884958909333543845888 - (79580807168700681134510778407211650622997682805448266193178495412880891522442252215479285568374158096788130331056849075076050526911538862618658467439 : Int) * 162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715) * (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 : Int) = (-261783943304859465345614505152636441188718079066419469107657610601108872791461066265943884195629583647324882786278831073148343063085474453978893237481955821458671 : Int) * 162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715 * 2271986193919024559528486150549120278544081832496983687857181478961868833016798985337735074626583600855479219260127037094295645613222315912884958909333543845888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) / ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2))))) = N3.frac (-261783943304859465345614505152636441188718079066419469107657610601108872791461066265943884195629583647324882786278831073148343063085474453978893237481955821458671) (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G039082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-261783943304859465345614505152636441188718079066419469107657610601108872791461066265943884195629583647324882786278831073148343063085474453978893237481955821458671 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880) * (83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000 : Int) = (321965423725987953519986836989429079140687032188040144590002591337409342209762194121931255951998315521323382209155152573202496371492188346013880466259575327336258993384311796801 : Int) * 874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) / ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2))))) + ((q11EdgeS002G039082F04LogK : Rat) * L2.lo)) = N3.frac (321965423725987953519986836989429079140687032188040144590002591337409342209762194121931255951998315521323382209155152573202496371492188346013880466259575327336258993384311796801) (83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2271986193919024559528486150549120278544081832496983687857181478961868833016798985337735074626583600855479219260127037094295645613222315912884958909333543845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-48681889118419024572073685366665420505381243352909641543362684037767522095398610499401755224711249881575131514290425184390787964500505208 : Int) * 2271986193919024559528486150549120278544081832496983687857181478961868833016798985337735074626583600855479219260127037094295645613222315912884958909333543845888 + (79580807168700681134510778407211650622997682805448266193178495412880891522442252215479285568374158096788130331056849075076050526911538862618658467439 : Int) * 162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715) * (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 : Int) = (-261783943243582243825714980679063141815165108086711253347462445632361431323542779793663349989710533759676781051751970718234569275276915548257008313265588801530641 : Int) * 162663770574377652216438423159781345725140995426468606415455233295680153050757050027349830211162532062528490593718515481016263613467022715 * 2271986193919024559528486150549120278544081832496983687857181478961868833016798985337735074626583600855479219260127037094295645613222315912884958909333543845888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) / ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2))))) = N3.frac (-261783943243582243825714980679063141815165108086711253347462445632361431323542779793663349989710533759676781051751970718234569275276915548257008313265588801530641) (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815125548497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-261783943243582243825714980679063141815165108086711253347462445632361431323542779793663349989710533759676781051751970718234569275276915548257008313265588801530641 : Int) * 815125548497 + (1 : Int) * 874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880) * (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 : Int) = (-261783943242509139582728485981863221265683016778064315777651652819830114563032833084523981811162458096867545827151735770392114777453220862462772438343992699939601 : Int) * 874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 * 815125548497 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) / ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2))))) + ((q11EdgeS002G039082F04LogUp - q11EdgeS002G039082F04LogDown) / q11EdgeS002G039082F04LogDown)) = N3.frac (-261783943242509139582728485981863221265683016778064315777651652819830114563032833084523981811162458096867545827151735770392114777453220862462772438343992699939601) (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G039082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-261783943242509139582728485981863221265683016778064315777651652819830114563032833084523981811162458096867545827151735770392114777453220862462772438343992699939601 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880) * (83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000 : Int) = (321965423731934143950450084982776835207538253777712578555060230155611054870301661208515520648952654663797318765162013632461184848257167426901097390975047231259087119822506118079 : Int) * 874714684658824455418467167961411307239471505511338719825014869400319500711467609355028003731234686329359499415148909281303823561090591626460709180093414380666880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) / ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2))))) + ((q11EdgeS002G039082F04LogUp - q11EdgeS002G039082F04LogDown) / q11EdgeS002G039082F04LogDown)) + ((q11EdgeS002G039082F04LogK : Rat) * L2.hi)) = N3.frac (321965423731934143950450084982776835207538253777712578555060230155611054870301661208515520648952654663797318765162013632461184848257167426901097390975047231259087119822506118079) (83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4243679307822 : Int) * 83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000 ≤ (321965423725987953519986836989429079140687032188040144590002591337409342209762194121931255951998315521323382209155152573202496371492188346013880466259575327336258993384311796801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73568633437228678719061374503555084206812559937865339192031830703179572094397645803988447476879290282254571695259019375587816569402147418374698394776093586303878842186859544576 rfl
  have hInt115 : (321965423725987953519986836989429079140687032188040144590002591337409342209762194121931255951998315521323382209155152573202496371492188346013880466259575327336258993384311796801 : Int) * 1099511627776 < ((4243679307822 : Int)+1) * 83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9850659457022615933731286015225748774246658040739809106709974316229559977237372483196077415091791101389484569155663897851955422431595832134631322868923501696121157813140455423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) / ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2))))) + ((q11EdgeS002G039082F04LogK : Rat) * L2.lo))) = N3.frac (4243679307822) 1099511627776 := root129_rdn_cert (4243679307822 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4243679307902 : Int)-1) * 83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000 < (321965423731934143950450084982776835207538253777712578555060230155611054870301661208515520648952654663797318765162013632461184848257167426901097390975047231259087119822506118079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21350014056096340058198086220435403577946559184452986255479258670635317097072409852727761099033823324029320696287203732601933031428681792463009435002376819839258088760152162303 rfl
  have hInt119 : (321965423731934143950450084982776835207538253777712578555060230155611054870301661208515520648952654663797318765162013632461184848257167426901097390975047231259087119822506118079 : Int) * 1099511627776 ≤ (4243679307902 : Int) * 83419292894251294652792660518780832981059217978605148298741805019409132071635018287184524891971081383644056264414683273439771991833743250509329717645017088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62069278838154954594594574298345429403112658794152162043262546348773814974562608434456763792937258059614735568127479540837838960405061458046320282642640268160741911239847837696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) / ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2))))) + ((q11EdgeS002G039082F04LogUp - q11EdgeS002G039082F04LogDown) / q11EdgeS002G039082F04LogDown)) + ((q11EdgeS002G039082F04LogK : Rat) * L2.hi))) = N3.frac (4243679307902) 1099511627776 := root129_rup_cert (4243679307902 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G039082F04LogPositive.lo = N3.frac (2121839653911) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G039082F04LogPositive.hi = N3.frac (2121839653951) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4243679307822 : Int) * 549755813888 = (2121839653911 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) / ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2))))) + ((q11EdgeS002G039082F04LogK : Rat) * L2.lo))) = q11EdgeS002G039082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4243679307902 : Int) * 549755813888 = (2121839653951 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G039082F04LogY * q11EdgeS002G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082F04LogY) * q11EdgeS002G039082F04LogP6) / ((1 : Rat) - (q11EdgeS002G039082F04LogY ^ 2))))) + ((q11EdgeS002G039082F04LogUp - q11EdgeS002G039082F04LogDown) / q11EdgeS002G039082F04LogDown)) + ((q11EdgeS002G039082F04LogK : Rat) * L2.hi))) = q11EdgeS002G039082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G039082F04LogValue : QI := ⟨((2121839653911 : Rat) / 549755813888), ((2121839653951 : Rat) / 549755813888)⟩
theorem q11EdgeS002G039082F04LogValue_exact : logI q11EdgeS002G039082F04LogArgument = q11EdgeS002G039082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082F04LogArgument q11EdgeS002G039082F04LogK q11EdgeS002G039082F04LogPositive q11EdgeS002G039082F04LogValue q11EdgeS002G039082F04LogK_exact q11EdgeS002G039082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F04LogArgument = N3.frac (75393113132264498277075163248673651658689961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (75393113132264498277075163248673651658689961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75393113132264498277075163248673651658689960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082F04LogPositive.lo = N3.frac (2121839653911) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G039082F04LogPositive.hi = N3.frac (2121839653951) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G039082F04LogValue.lo = N3.frac (2121839653911) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G039082F04LogValue.hi = N3.frac (2121839653951) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2121839653911 : Int) * 549755813888 = (2121839653911 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G039082F04LogPositive.lo = q11EdgeS002G039082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2121839653951 : Int) * 549755813888 = (2121839653951 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G039082F04LogPositive.hi = q11EdgeS002G039082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082F04AtanMagnitude : Rat := ((8678933759718633840781 : Rat) / 263100601825000000000)
def q11EdgeS002G039082F04AtanReduced : Rat := ((263100601825000000000 : Rat) / 8678933759718633840781)
def q11EdgeS002G039082F04AtanRatio : Rat := ((263100601825000000000 : Rat) / 8678933759718633840781)
def q11EdgeS002G039082F04AtanDown : Rat := ((2083220841 : Rat) / 68719476736)
def q11EdgeS002G039082F04AtanUp : Rat := ((33331533457 : Rat) / 1099511627776)
def q11EdgeS002G039082F04AtanIndex : Nat := 0
theorem q11EdgeS002G039082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082F04AtanArgument = q11EdgeS002G039082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082F04AtanArgument = N3.frac (8678933759718633840781) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (8678933759718633840781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8678933759718633840781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082F04AtanMagnitude = N3.frac (8678933759718633840781) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8678933759718633840781 : Int) * 263100601825000000000 = (8678933759718633840781 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082F04AtanArgument = q11EdgeS002G039082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082F04AtanMagnitude = q11EdgeS002G039082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G039082F04AtanMagnitude = N3.frac (8678933759718633840781) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (8678933759718633840781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8415833157893633840780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8678933759718633840781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8678933759718633840781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (8678933759718633840781 : Int) = (263100601825000000000 : Int) * 1 * (8678933759718633840781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082F04AtanMagnitude) = N3.frac (263100601825000000000) (8678933759718633840781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082F04AtanReduced = N3.frac (263100601825000000000) (8678933759718633840781) := rfl
  have hInt14 : (8678933759718633840781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8678933759718633840781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 8678933759718633840781 = (263100601825000000000 : Int) * 8678933759718633840781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082F04AtanMagnitude) = q11EdgeS002G039082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082F04AtanIndex_exact : atIdx q11EdgeS002G039082F04AtanReduced = q11EdgeS002G039082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G039082F04AtanReduced = N3.frac (263100601825000000000) (8678933759718633840781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8678933759718633840781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8678933759718633840780 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (263100601825000000000 : Int) * 8 < (1 : Int) * 8678933759718633840781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6574128945118633840780 rfl
  have hBridge13 : q11EdgeS002G039082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G039082F04AtanIndex]
theorem q11EdgeS002G039082F04AtanRatio_exact : (q11EdgeS002G039082F04AtanReduced - (q11EdgeS002G039082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082F04AtanReduced * ((q11EdgeS002G039082F04AtanIndex : Rat) / 4)) = q11EdgeS002G039082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G039082F04AtanReduced = N3.frac (263100601825000000000) (8678933759718633840781) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G039082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G039082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G039082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8678933759718633840781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8678933759718633840781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 1 - (0 : Int) * 8678933759718633840781) * (8678933759718633840781 : Int) = (263100601825000000000 : Int) * 8678933759718633840781 * 1 := rfl
  have hBridge16 : (q11EdgeS002G039082F04AtanReduced - ((q11EdgeS002G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (263100601825000000000) (8678933759718633840781) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8678933759718633840781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8678933759718633840781 * 1 := rfl
  have hBridge22 : (q11EdgeS002G039082F04AtanReduced * ((q11EdgeS002G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082F04AtanReduced * ((q11EdgeS002G039082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8678933759718633840781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8678933759718633840781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (263100601825000000000 : Int) * 1 * (8678933759718633840781 : Int) = (263100601825000000000 : Int) * 8678933759718633840781 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082F04AtanReduced - ((q11EdgeS002G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082F04AtanReduced * ((q11EdgeS002G039082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (263100601825000000000) (8678933759718633840781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082F04AtanRatio = N3.frac (263100601825000000000) (8678933759718633840781) := rfl
  have hInt35 : (8678933759718633840781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8678933759718633840781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (263100601825000000000 : Int) * 8678933759718633840781 = (263100601825000000000 : Int) * 8678933759718633840781 := rfl
  have hBridge38 : ((q11EdgeS002G039082F04AtanReduced - ((q11EdgeS002G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082F04AtanReduced * ((q11EdgeS002G039082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082F04AtanDown_exact : rdn q11EdgeS002G039082F04AtanRatio = q11EdgeS002G039082F04AtanDown := by
  have hBridge1 : q11EdgeS002G039082F04AtanRatio = N3.frac (263100601825000000000) (8678933759718633840781) := rfl
  have hInt2 : 0 < (8678933759718633840781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33331533456 : Int) * 8678933759718633840781 ≤ (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6981477280594321330864 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 < ((33331533456 : Int)+1) * 8678933759718633840781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1697456479124312509916 rfl
  have hBridge5 : (rdn q11EdgeS002G039082F04AtanRatio) = N3.frac (33331533456) 1099511627776 := root129_rdn_cert (33331533456 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33331533456 : Int) * 68719476736 = (2083220841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082F04AtanRatio) = q11EdgeS002G039082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082F04AtanUp_exact : rup q11EdgeS002G039082F04AtanRatio = q11EdgeS002G039082F04AtanUp := by
  have hBridge1 : q11EdgeS002G039082F04AtanRatio = N3.frac (263100601825000000000) (8678933759718633840781) := rfl
  have hInt2 : 0 < (8678933759718633840781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33331533457 : Int)-1) * 8678933759718633840781 < (263100601825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6981477280594321330863 rfl
  have hInt4 : (263100601825000000000 : Int) * 1099511627776 ≤ (33331533457 : Int) * 8678933759718633840781 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1697456479124312509917 rfl
  have hBridge5 : (rup q11EdgeS002G039082F04AtanRatio) = N3.frac (33331533457) 1099511627776 := root129_rup_cert (33331533457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082F04AtanUp = N3.frac (33331533457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33331533457 : Int) * 1099511627776 = (33331533457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082F04AtanRatio) = q11EdgeS002G039082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082F04AtanH0 : Rat := ((903912066713425275146395545369864644014619815028503887217516445363455596893021252256676453159898301279217458157 : Rat) / (385 * 2 ^ 360))
def q11EdgeS002G039082F04AtanH1 : Rat := ((191363940129911993750047179881031251600647024059038685335222420393330545094443085016990889 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS002G039082F04AtanH2 : Rat := ((8103727306608747824409263802576587277270635328022956280666313368397 : Rat) / (385 * 2 ^ 216))
def q11EdgeS002G039082F04AtanH3 : Rat := ((245132990020800868681885863500693586234150375 : Rat) / (77 * 2 ^ 144))
def q11EdgeS002G039082F04AtanH4 : Rat := ((51906973029914706625127 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G039082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082F04AtanP1 : Rat := ((4339809072376747281 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G039082F04AtanP2 : Rat := ((18833942784683523720012204977740892961 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G039082F04AtanP3 : Rat := ((81735715765594135623675241120137088849707289137568789041 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G039082F04AtanP4 : Rat := ((354717400816732563924900613340723266392660780515130725532645856173659347521 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G039082F04AtanP5 : Rat := ((1539405794194355006600194781237300052803691786685038783346931798989635646858579733510770840401 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G039082F04AtanP6 : Rat := ((6680727231713993736150514022866050591845083261622567426036477509626005849173236405660031809007211416207161699681 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G039082F04AtanH6_exact : hsum (-q11EdgeS002G039082F04AtanDown ^ 2) 6 0 = q11EdgeS002G039082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge8 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (-4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082F04AtanH5_exact : hsum (-q11EdgeS002G039082F04AtanDown ^ 2) 5 1 = q11EdgeS002G039082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge8 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (-4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4339809072376747281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH6)) = q11EdgeS002G039082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F04AtanDown ^ 2) 5 0 q11EdgeS002G039082F04AtanH6 q11EdgeS002G039082F04AtanH5 q11EdgeS002G039082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cecb9a2c2e971d74 : q11EdgeS002G039082F04AtanH4 = N3.frac (51906973029914706625127) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanH4_exact : hsum (-q11EdgeS002G039082F04AtanDown ^ 2) 4 2 = q11EdgeS002G039082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge8 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (-4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F04AtanH4 = N3.frac (51906973029914706625127) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cecb9a2c2e971d74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4339809072376747281 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-4339809072376747281 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH5) = N3.frac (-4339809072376747281) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-4339809072376747281 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51906973029914706625127 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH5)) = N3.frac (51906973029914706625127) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51906973029914706625127 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51906973029914706625127 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH5)) = q11EdgeS002G039082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F04AtanDown ^ 2) 4 1 q11EdgeS002G039082F04AtanH5 q11EdgeS002G039082F04AtanH4 q11EdgeS002G039082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9d9728ea1109269b : q11EdgeS002G039082F04AtanH3 = N3.frac (245132990020800868681885863500693586234150375) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanH3_exact : hsum (-q11EdgeS002G039082F04AtanDown ^ 2) 3 3 = q11EdgeS002G039082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge8 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (-4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F04AtanH3 = N3.frac (245132990020800868681885863500693586234150375) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9d9728ea1109269b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F04AtanH4 = N3.frac (51906973029914706625127) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cecb9a2c2e971d74
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4339809072376747281 : Int) * (51906973029914706625127 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-25029594719426553572433928348341475947743 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH4) = N3.frac (-25029594719426553572433928348341475947743) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-25029594719426553572433928348341475947743 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245132990020800868681885863500693586234150375 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH4)) = N3.frac (245132990020800868681885863500693586234150375) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245132990020800868681885863500693586234150375 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245132990020800868681885863500693586234150375 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH4)) = q11EdgeS002G039082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F04AtanDown ^ 2) 3 2 q11EdgeS002G039082F04AtanH4 q11EdgeS002G039082F04AtanH3 q11EdgeS002G039082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bbe7f18cf9850512 : q11EdgeS002G039082F04AtanH2 = N3.frac (8103727306608747824409263802576587277270635328022956280666313368397) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanH2_exact : hsum (-q11EdgeS002G039082F04AtanDown ^ 2) 2 4 = q11EdgeS002G039082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge8 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (-4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F04AtanH2 = N3.frac (8103727306608747824409263802576587277270635328022956280666313368397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bbe7f18cf9850512
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F04AtanH3 = N3.frac (245132990020800868681885863500693586234150375) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9d9728ea1109269b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4339809072376747281 : Int) * (245132990020800868681885863500693586234150375 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-1063830374031110266084865813207202256857403563865057183126380375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH3) = N3.frac (-1063830374031110266084865813207202256857403563865057183126380375) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-1063830374031110266084865813207202256857403563865057183126380375 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8103727306608747824409263802576587277270635328022956280666313368397 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH3)) = N3.frac (8103727306608747824409263802576587277270635328022956280666313368397) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8103727306608747824409263802576587277270635328022956280666313368397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8103727306608747824409263802576587277270635328022956280666313368397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH3)) = q11EdgeS002G039082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F04AtanDown ^ 2) 2 3 q11EdgeS002G039082F04AtanH3 q11EdgeS002G039082F04AtanH2 q11EdgeS002G039082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f607805ee579e447 : q11EdgeS002G039082F04AtanH1 = N3.frac (191363940129911993750047179881031251600647024059038685335222420393330545094443085016990889) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanH1_exact : hsum (-q11EdgeS002G039082F04AtanDown ^ 2) 1 5 = q11EdgeS002G039082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge8 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (-4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F04AtanH1 = N3.frac (191363940129911993750047179881031251600647024059038685335222420393330545094443085016990889) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f607805ee579e447
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F04AtanH2 = N3.frac (8103727306608747824409263802576587277270635328022956280666313368397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bbe7f18cf9850512
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4339809072376747281 : Int) * (8103727306608747824409263802576587277270635328022956280666313368397 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-35168629285287826591661885164923946009531332646728626452070236845287085127421521078557 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH2) = N3.frac (-35168629285287826591661885164923946009531332646728626452070236845287085127421521078557) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-35168629285287826591661885164923946009531332646728626452070236845287085127421521078557 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191363940129911993750047179881031251600647024059038685335222420393330545094443085016990889 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH2)) = N3.frac (191363940129911993750047179881031251600647024059038685335222420393330545094443085016990889) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191363940129911993750047179881031251600647024059038685335222420393330545094443085016990889 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191363940129911993750047179881031251600647024059038685335222420393330545094443085016990889 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH2)) = q11EdgeS002G039082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F04AtanDown ^ 2) 1 4 q11EdgeS002G039082F04AtanH2 q11EdgeS002G039082F04AtanH1 q11EdgeS002G039082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e434ab04a42d76b7 : q11EdgeS002G039082F04AtanH0 = N3.frac (903912066713425275146395545369864644014619815028503887217516445363455596893021252256676453159898301279217458157) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanH0_exact : hsum (-q11EdgeS002G039082F04AtanDown ^ 2) 0 6 = q11EdgeS002G039082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge8 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (-4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082F04AtanH0 = N3.frac (903912066713425275146395545369864644014619815028503887217516445363455596893021252256676453159898301279217458157) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e434ab04a42d76b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082F04AtanH1 = N3.frac (191363940129911993750047179881031251600647024059038685335222420393330545094443085016990889) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f607805ee579e447
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4339809072376747281 : Int) * (191363940129911993750047179881031251600647024059038685335222420393330545094443085016990889 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-276827654500517591054484394030111525017966301199263004790578676444877776102998476847661218237649388077507603 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH1) = N3.frac (-276827654500517591054484394030111525017966301199263004790578676444877776102998476847661218237649388077507603) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-276827654500517591054484394030111525017966301199263004790578676444877776102998476847661218237649388077507603 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (903912066713425275146395545369864644014619815028503887217516445363455596893021252256676453159898301279217458157 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH1)) = N3.frac (903912066713425275146395545369864644014619815028503887217516445363455596893021252256676453159898301279217458157) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (903912066713425275146395545369864644014619815028503887217516445363455596893021252256676453159898301279217458157 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (903912066713425275146395545369864644014619815028503887217516445363455596893021252256676453159898301279217458157 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082F04AtanDown ^ 2)) * q11EdgeS002G039082F04AtanH1)) = q11EdgeS002G039082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082F04AtanDown ^ 2) 0 5 q11EdgeS002G039082F04AtanH1 q11EdgeS002G039082F04AtanH0 q11EdgeS002G039082F04AtanH1_exact hBridge33
theorem q11EdgeS002G039082F04AtanP0_exact : (q11EdgeS002G039082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G039082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84955cfe3378fa6b : q11EdgeS002G039082F04AtanP1 = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanP1_exact : (q11EdgeS002G039082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G039082F04AtanP1 = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_84955cfe3378fa6b
  have hBridge2 : q11EdgeS002G039082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge10 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4339809072376747281 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F04AtanP0 * (q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4339809072376747281 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (4339809072376747281 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F04AtanP0 * (q11EdgeS002G039082F04AtanDown ^ 2)) = q11EdgeS002G039082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04AtanDown ^ 2) 0 q11EdgeS002G039082F04AtanP0 q11EdgeS002G039082F04AtanP1 q11EdgeS002G039082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21360e70980df3b1 : q11EdgeS002G039082F04AtanP2 = N3.frac (18833942784683523720012204977740892961) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanP2_exact : (q11EdgeS002G039082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G039082F04AtanP2 = N3.frac (18833942784683523720012204977740892961) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_21360e70980df3b1
  have hBridge2 : q11EdgeS002G039082F04AtanP1 = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_84955cfe3378fa6b
  have hBridge3 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge10 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4339809072376747281 : Int) * (4339809072376747281 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (18833942784683523720012204977740892961 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F04AtanP1 * (q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (18833942784683523720012204977740892961) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18833942784683523720012204977740892961 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (18833942784683523720012204977740892961 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F04AtanP1 * (q11EdgeS002G039082F04AtanDown ^ 2)) = q11EdgeS002G039082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04AtanDown ^ 2) 1 q11EdgeS002G039082F04AtanP1 q11EdgeS002G039082F04AtanP2 q11EdgeS002G039082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6e89fd66fb7b3343 : q11EdgeS002G039082F04AtanP3 = N3.frac (81735715765594135623675241120137088849707289137568789041) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanP3_exact : (q11EdgeS002G039082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G039082F04AtanP3 = N3.frac (81735715765594135623675241120137088849707289137568789041) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_6e89fd66fb7b3343
  have hBridge2 : q11EdgeS002G039082F04AtanP2 = N3.frac (18833942784683523720012204977740892961) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_21360e70980df3b1
  have hBridge3 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge10 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18833942784683523720012204977740892961 : Int) * (4339809072376747281 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (81735715765594135623675241120137088849707289137568789041 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F04AtanP2 * (q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (81735715765594135623675241120137088849707289137568789041) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81735715765594135623675241120137088849707289137568789041 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (81735715765594135623675241120137088849707289137568789041 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F04AtanP2 * (q11EdgeS002G039082F04AtanDown ^ 2)) = q11EdgeS002G039082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04AtanDown ^ 2) 2 q11EdgeS002G039082F04AtanP2 q11EdgeS002G039082F04AtanP3 q11EdgeS002G039082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d42d9441f5e3c90e : q11EdgeS002G039082F04AtanP4 = N3.frac (354717400816732563924900613340723266392660780515130725532645856173659347521) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanP4_exact : (q11EdgeS002G039082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G039082F04AtanP4 = N3.frac (354717400816732563924900613340723266392660780515130725532645856173659347521) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d42d9441f5e3c90e
  have hBridge2 : q11EdgeS002G039082F04AtanP3 = N3.frac (81735715765594135623675241120137088849707289137568789041) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_6e89fd66fb7b3343
  have hBridge3 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge10 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81735715765594135623675241120137088849707289137568789041 : Int) * (4339809072376747281 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (354717400816732563924900613340723266392660780515130725532645856173659347521 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F04AtanP3 * (q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (354717400816732563924900613340723266392660780515130725532645856173659347521) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (354717400816732563924900613340723266392660780515130725532645856173659347521 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (354717400816732563924900613340723266392660780515130725532645856173659347521 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F04AtanP3 * (q11EdgeS002G039082F04AtanDown ^ 2)) = q11EdgeS002G039082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04AtanDown ^ 2) 3 q11EdgeS002G039082F04AtanP3 q11EdgeS002G039082F04AtanP4 q11EdgeS002G039082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_67892026db67c9c5 : q11EdgeS002G039082F04AtanP5 = N3.frac (1539405794194355006600194781237300052803691786685038783346931798989635646858579733510770840401) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanP5_exact : (q11EdgeS002G039082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G039082F04AtanP5 = N3.frac (1539405794194355006600194781237300052803691786685038783346931798989635646858579733510770840401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_67892026db67c9c5
  have hBridge2 : q11EdgeS002G039082F04AtanP4 = N3.frac (354717400816732563924900613340723266392660780515130725532645856173659347521) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d42d9441f5e3c90e
  have hBridge3 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge10 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (354717400816732563924900613340723266392660780515130725532645856173659347521 : Int) * (4339809072376747281 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1539405794194355006600194781237300052803691786685038783346931798989635646858579733510770840401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F04AtanP4 * (q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (1539405794194355006600194781237300052803691786685038783346931798989635646858579733510770840401) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1539405794194355006600194781237300052803691786685038783346931798989635646858579733510770840401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1539405794194355006600194781237300052803691786685038783346931798989635646858579733510770840401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F04AtanP4 * (q11EdgeS002G039082F04AtanDown ^ 2)) = q11EdgeS002G039082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04AtanDown ^ 2) 4 q11EdgeS002G039082F04AtanP4 q11EdgeS002G039082F04AtanP5 q11EdgeS002G039082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c6f157914bba6d41 : q11EdgeS002G039082F04AtanP6 = N3.frac (6680727231713993736150514022866050591845083261622567426036477509626005849173236405660031809007211416207161699681) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanP6_exact : (q11EdgeS002G039082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G039082F04AtanP6 = N3.frac (6680727231713993736150514022866050591845083261622567426036477509626005849173236405660031809007211416207161699681) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c6f157914bba6d41
  have hBridge2 : q11EdgeS002G039082F04AtanP5 = N3.frac (1539405794194355006600194781237300052803691786685038783346931798989635646858579733510770840401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_67892026db67c9c5
  have hBridge3 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2083220841 : Int) * (2083220841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4339809072376747281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082F04AtanDown ^ 2) = (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanDown) := pow_two q11EdgeS002G039082F04AtanDown
  have hBridge10 : (q11EdgeS002G039082F04AtanDown ^ 2) = N3.frac (4339809072376747281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1539405794194355006600194781237300052803691786685038783346931798989635646858579733510770840401 : Int) * (4339809072376747281 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (6680727231713993736150514022866050591845083261622567426036477509626005849173236405660031809007211416207161699681 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082F04AtanP5 * (q11EdgeS002G039082F04AtanDown ^ 2)) = N3.frac (6680727231713993736150514022866050591845083261622567426036477509626005849173236405660031809007211416207161699681) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6680727231713993736150514022866050591845083261622567426036477509626005849173236405660031809007211416207161699681 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (6680727231713993736150514022866050591845083261622567426036477509626005849173236405660031809007211416207161699681 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082F04AtanP5 * (q11EdgeS002G039082F04AtanDown ^ 2)) = q11EdgeS002G039082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082F04AtanDown ^ 2) 5 q11EdgeS002G039082F04AtanP5 q11EdgeS002G039082F04AtanP6 q11EdgeS002G039082F04AtanP5_exact hBridge19
def q11EdgeS002G039082F04AtanSeries : QI := ⟨((8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707 : Rat) / (385 * 2 ^ 468)), ((8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357 : Rat) / (385 * 2 ^ 468))⟩
def q11EdgeS002G039082F04AtanShifted : QI := ⟨((8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707 : Rat) / (385 * 2 ^ 468)), ((8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357 : Rat) / (385 * 2 ^ 468))⟩
def q11EdgeS002G039082F04AtanPositive : QI := ⟨((8621600180394763510768236555377121303245225042559909786629524556746051269385656238822265768437105667237511074637577668530165564518070582483080581618401882951 : Rat) / (7343292236328125 * 2 ^ 468)), ((8621600180399853641771627800036437146477769930205238856739984008397614816193442314686714696039365742812772042583329557234241269718987289225173771019873078457 : Rat) / (7343292236328125 * 2 ^ 468))⟩
def q11EdgeS002G039082F04AtanValue : QI := ⟨((1693787497547 : Rat) / 1099511627776), ((1693787497549 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6fc634a91a7183f1 : q11EdgeS002G039082F04AtanSeries.lo = N3.frac (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_094381630377133e : q11EdgeS002G039082F04AtanSeries.hi = N3.frac (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanSeries_exact : atser q11EdgeS002G039082F04AtanRatio = q11EdgeS002G039082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082F04AtanRatio q11EdgeS002G039082F04AtanDown q11EdgeS002G039082F04AtanUp q11EdgeS002G039082F04AtanH0 q11EdgeS002G039082F04AtanP6 q11EdgeS002G039082F04AtanSeries
    q11EdgeS002G039082F04AtanDown_exact q11EdgeS002G039082F04AtanUp_exact q11EdgeS002G039082F04AtanH0_exact q11EdgeS002G039082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F04AtanDown = N3.frac (2083220841) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G039082F04AtanUp = N3.frac (33331533457) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082F04AtanH0 = N3.frac (903912066713425275146395545369864644014619815028503887217516445363455596893021252256676453159898301279217458157) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e434ab04a42d76b7
  have hBridge7 : q11EdgeS002G039082F04AtanP6 = N3.frac (6680727231713993736150514022866050591845083261622567426036477509626005849173236405660031809007211416207161699681) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c6f157914bba6d41
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (2083220841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2083220841 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G039082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2083220841 : Int) * (903912066713425275146395545369864644014619815028503887217516445363455596893021252256676453159898301279217458157 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (1883048455808789907681130526144063079760301907358944306901043759241388519225636720157026668616660446665362769003707850037 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanH0) = N3.frac (1883048455808789907681130526144063079760301907358944306901043759241388519225636720157026668616660446665362769003707850037) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2083220841 : Int) * (6680727231713993736150514022866050591845083261622567426036477509626005849173236405660031809007211416207161699681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (13917430202142827902492205925297307144292062093992387937846915974280673500585588699690908625246754341535884426232442251721 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanP6) = N3.frac (13917430202142827902492205925297307144292062093992387937846915974280673500585588699690908625246754341535884426232442251721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13917430202142827902492205925297307144292062093992387937846915974280673500585588699690908625246754341535884426232442251721 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1070571554010986761730169686561331318791697084153260610603608921098513346198891438437762201942058026271991109710187865517 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanP6) / (13 : Rat)) = N3.frac (1070571554010986761730169686561331318791697084153260610603608921098513346198891438437762201942058026271991109710187865517) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((1883048455808789907681130526144063079760301907358944306901043759241388519225636720157026668616660446665362769003707850037 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (1070571554010986761730169686561331318791697084153260610603608921098513346198891438437762201942058026271991109710187865517 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanH0) - ((q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanP6) / (13 : Rat))) = N3.frac (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((1883048455808789907681130526144063079760301907358944306901043759241388519225636720157026668616660446665362769003707850037 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (1070571554010986761730169686561331318791697084153260610603608921098513346198891438437762201942058026271991109710187865517 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (8892444913330871738177173100604502962655280302718511940231659233607737032944073370650624004884633811811302909307681040701319635334201914730797 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanH0) + ((q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanP6) / (13 : Rat))) = N3.frac (8892444913330871738177173100604502962655280302718511940231659233607737032944073370650624004884633811811302909307681040701319635334201914730797) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33331533457 : Int) * 68719476736 - (2083220841 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G039082F04AtanUp - q11EdgeS002G039082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((8892444913330871738177173100604502962655280302718511940231659233607737032944073370650624004884633811811302909307681040701319635334201914730797 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 468 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357 : Int) * ((385 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanH0) + ((q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G039082F04AtanUp - q11EdgeS002G039082F04AtanDown)) = N3.frac (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G039082F04AtanSeries.lo = N3.frac (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6fc634a91a7183f1
  have hBridge52 : q11EdgeS002G039082F04AtanSeries.hi = N3.frac (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_094381630377133e
  have hInt53 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanH0) - ((q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanP6) / (13 : Rat))) = q11EdgeS002G039082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanH0) + ((q11EdgeS002G039082F04AtanDown * q11EdgeS002G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G039082F04AtanUp - q11EdgeS002G039082F04AtanDown)) = q11EdgeS002G039082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7acf7365c4556b9e : q11EdgeS002G039082F04AtanShifted.lo = N3.frac (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a435882d04ef5ac : q11EdgeS002G039082F04AtanShifted.hi = N3.frac (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanShifted_exact : atanS q11EdgeS002G039082F04AtanReduced = q11EdgeS002G039082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082F04AtanReduced q11EdgeS002G039082F04AtanRatio q11EdgeS002G039082F04AtanIndex q11EdgeS002G039082F04AtanSeries q11EdgeS002G039082F04AtanShifted
    q11EdgeS002G039082F04AtanIndex_exact q11EdgeS002G039082F04AtanRatio_exact q11EdgeS002G039082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F04AtanSeries.lo = N3.frac (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6fc634a91a7183f1
  have hBridge5 : q11EdgeS002G039082F04AtanSeries.hi = N3.frac (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_094381630377133e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 468 : Nat) : Int) + (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707 : Int) * 1) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707 : Int) * 1 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G039082F04AtanSeries.lo) = N3.frac (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 468 : Nat) : Int) + (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357 : Int) * 1) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357 : Int) * 1 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G039082F04AtanSeries.hi) = N3.frac (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G039082F04AtanShifted.lo = N3.frac (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7acf7365c4556b9e
  have hBridge17 : q11EdgeS002G039082F04AtanShifted.hi = N3.frac (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8a435882d04ef5ac
  have hInt18 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G039082F04AtanSeries.lo) = q11EdgeS002G039082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G039082F04AtanSeries.hi) = q11EdgeS002G039082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G039082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a68e6866eb28d588 : q11EdgeS002G039082F04AtanPositive.lo = N3.frac (8621600180394763510768236555377121303245225042559909786629524556746051269385656238822265768437105667237511074637577668530165564518070582483080581618401882951) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4aebd422794eb623 : q11EdgeS002G039082F04AtanPositive.hi = N3.frac (8621600180399853641771627800036437146477769930205238856739984008397614816193442314686714696039365742812772042583329557234241269718987289225173771019873078457) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082F04AtanPositive_exact : atanP q11EdgeS002G039082F04AtanMagnitude = q11EdgeS002G039082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082F04AtanMagnitude q11EdgeS002G039082F04AtanReduced q11EdgeS002G039082F04AtanShifted q11EdgeS002G039082F04AtanPositive
    q11EdgeS002G039082F04AtanReduced_exact q11EdgeS002G039082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F04AtanMagnitude = N3.frac (8678933759718633840781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (8678933759718633840781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8415833157893633840780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082F04AtanShifted.lo = N3.frac (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7acf7365c4556b9e
  have hBridge24 : q11EdgeS002G039082F04AtanShifted.hi = N3.frac (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8a435882d04ef5ac
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 468 : Nat) : Int) - (8892444913597741196236301530838925327879052109174269008736581578967895692578230671526915471102231348398826343699554944756354729122740677421357 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) = (8621600180394763510768236555377121303245225042559909786629524556746051269385656238822265768437105667237511074637577668530165564518070582483080581618401882951 : Int) * 100000000000000000000 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082F04AtanShifted.hi) = N3.frac (8621600180394763510768236555377121303245225042559909786629524556746051269385656238822265768437105667237511074637577668530165564518070582483080581618401882951) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 468 : Nat) : Int) - (8892444913330871737352833004016043156123049644066286824762052478809726362779294501404768728311487404214226013812296360471886480857357258282707 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) = (8621600180399853641771627800036437146477769930205238856739984008397614816193442314686714696039365742812772042583329557234241269718987289225173771019873078457 : Int) * 200000000000000000000 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082F04AtanShifted.lo) = N3.frac (8621600180399853641771627800036437146477769930205238856739984008397614816193442314686714696039365742812772042583329557234241269718987289225173771019873078457) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082F04AtanPositive.lo = N3.frac (8621600180394763510768236555377121303245225042559909786629524556746051269385656238822265768437105667237511074637577668530165564518070582483080581618401882951) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a68e6866eb28d588
  have hBridge46 : q11EdgeS002G039082F04AtanPositive.hi = N3.frac (8621600180399853641771627800036437146477769930205238856739984008397614816193442314686714696039365742812772042583329557234241269718987289225173771019873078457) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4aebd422794eb623
  have hInt47 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (8621600180394763510768236555377121303245225042559909786629524556746051269385656238822265768437105667237511074637577668530165564518070582483080581618401882951 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) = (8621600180394763510768236555377121303245225042559909786629524556746051269385656238822265768437105667237511074637577668530165564518070582483080581618401882951 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082F04AtanShifted.hi) = q11EdgeS002G039082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (8621600180399853641771627800036437146477769930205238856739984008397614816193442314686714696039365742812772042583329557234241269718987289225173771019873078457 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) = (8621600180399853641771627800036437146477769930205238856739984008397614816193442314686714696039365742812772042583329557234241269718987289225173771019873078457 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082F04AtanShifted.lo) = q11EdgeS002G039082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082F04AtanValue_exact : atanI q11EdgeS002G039082F04AtanArgument = q11EdgeS002G039082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082F04AtanArgument q11EdgeS002G039082F04AtanMagnitude q11EdgeS002G039082F04AtanPositive q11EdgeS002G039082F04AtanValue
    q11EdgeS002G039082F04AtanMagnitude_exact q11EdgeS002G039082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F04AtanArgument = N3.frac (8678933759718633840781) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (8678933759718633840781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8678933759718633840781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082F04AtanPositive.lo = N3.frac (8621600180394763510768236555377121303245225042559909786629524556746051269385656238822265768437105667237511074637577668530165564518070582483080581618401882951) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a68e6866eb28d588
  have hBridge10 : q11EdgeS002G039082F04AtanPositive.hi = N3.frac (8621600180399853641771627800036437146477769930205238856739984008397614816193442314686714696039365742812772042583329557234241269718987289225173771019873078457) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4aebd422794eb623
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1693787497547 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) ≤ (8621600180394763510768236555377121303245225042559909786629524556746051269385656238822265768437105667237511074637577668530165564518070582483080581618401882951 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3895706186596234415512027666891308312683981771307368717617318948042619537982208590735919821742615897992117238750613897031614932348886267825878799197432446976 rfl
  have hInt13 : (8621600180394763510768236555377121303245225042559909786629524556746051269385656238822265768437105667237511074637577668530165564518070582483080581618401882951 : Int) * 1099511627776 < ((1693787497547 : Int)+1) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1700951990479938641717765653846326601839056705984980346550155585648302980490955418875751268753363556825754177617635673056601500191446583374121200802567553023 rfl
  have hBridge14 : (rdn q11EdgeS002G039082F04AtanPositive.lo) = N3.frac (1693787497547) 1099511627776 := root129_rdn_cert (1693787497547 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1693787497549 : Int)-1) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) < (8621600180399853641771627800036437146477769930205238856739984008397614816193442314686714696039365742812772042583329557234241269718987289225173771019873078457 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3895706234651852949833263701275136512063740934338719462104851340484533884016711298302801123498602905205263835627030117938435857200669912920944139176228421631 rfl
  have hInt17 : (8621600180399853641771627800036437146477769930205238856739984008397614816193442314686714696039365742812772042583329557234241269718987289225173771019873078457 : Int) * 1099511627776 ≤ (1693787497549 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1700951942424320107396529619462498402459297542953629602062623193206388634456452711308869966997376549612607580741219452149780575339662938279055860823771578368 rfl
  have hBridge18 : (rup q11EdgeS002G039082F04AtanPositive.hi) = N3.frac (1693787497549) 1099511627776 := root129_rup_cert (1693787497549 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082F04AtanValue.lo = N3.frac (1693787497547) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G039082F04AtanValue.hi = N3.frac (1693787497549) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693787497547 : Int) * 1099511627776 = (1693787497547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082F04AtanPositive.lo) = q11EdgeS002G039082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693787497549 : Int) * 1099511627776 = (1693787497549 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082F04AtanPositive.hi) = q11EdgeS002G039082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082F04 : EV := ⟨⟨((3696116784407 : Rat) / 549755813888), ((7392233569091 : Rat) / 1099511627776)⟩, ⟨((2121839653911 : Rat) / 1099511627776), ((2121839653951 : Rat) / 1099511627776)⟩, ⟨((1693787497547 : Rat) / 1099511627776), ((1693787497549 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G039082F04AtU_exact : edge q11EdgeS002G039082F04U q11EdgeS002G039082Y = q11EdgeS002G039082F04 := by
  refine q11Edge082_exact q11EdgeS002G039082F04U q11EdgeS002G039082Y q11EdgeS002G039082F04LogArgument q11EdgeS002G039082F04AtanArgument q11EdgeS002G039082F04LogValue q11EdgeS002G039082F04AtanValue q11EdgeS002G039082F04
    q11EdgeS002G039082F04LogArgument_exact q11EdgeS002G039082F04AtanArgument_exact q11EdgeS002G039082F04LogValue_exact q11EdgeS002G039082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082F04U = N3.frac (8678933759718633840781) (1260559970508674845000) := rfl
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
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (8678933759718633840781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8678933759718633840781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082F04LogValue.lo = N3.frac (2121839653911) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G039082F04LogValue.hi = N3.frac (2121839653951) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2121839653911 : Int) * (1099511627776 : Int) = (2121839653911 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.lo) = N3.frac (2121839653911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2121839653951 : Int) * (1099511627776 : Int) = (2121839653951 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.hi) = N3.frac (2121839653951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082F04AtanValue.lo = N3.frac (1693787497547) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G039082F04AtanValue.hi = N3.frac (1693787497549) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2121839653911 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022328026135 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.lo) - (1 : Rat)) = N3.frac (1022328026135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (277200069016651926710930898944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8678933759718633840781 : Int) * (1022328026135 : Int) * (277200069016651926710930898944000 : Int) = (1774543443905913061484890719362287 : Int) * 1260559970508674845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.lo) - (1 : Rat))) = N3.frac (1774543443905913061484890719362287) (277200069016651926710930898944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (1693787497547 : Int) * (4331251078385186354858295296 : Int) = (1392614093650863785072734375 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082F04AtanValue.lo) = N3.frac (1392614093650863785072734375) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (277200069016651926710930898944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (277200069016651926710930898944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1774543443905913061484890719362287 : Int) * 4331251078385186354858295296 + (1392614093650863785072734375 : Int) * 277200069016651926710930898944000) * (277200069016651926710930898944000 : Int) = (1863670745899568343729545719362287 : Int) * 277200069016651926710930898944000 * 4331251078385186354858295296 := rfl
  have hBridge57 : ((q11EdgeS002G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F04AtanValue.lo)) = N3.frac (1863670745899568343729545719362287) (277200069016651926710930898944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2121839653951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022328026175 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.hi) - (1 : Rat)) = N3.frac (1022328026175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55440013803330385342186179788800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8678933759718633840781 : Int) * (1022328026175 : Int) * (55440013803330385342186179788800 : Int) = (354908688795068906312527958017707 : Int) * 1260559970508674845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.hi) - (1 : Rat))) = N3.frac (354908688795068906312527958017707) (55440013803330385342186179788800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (1693787497549 : Int) * (4331251078385186354858295296 : Int) = (1392614093652508163834140625 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082F04AtanValue.hi) = N3.frac (1392614093652508163834140625) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55440013803330385342186179788800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1911724613907944322144351027200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((354908688795068906312527958017707 : Int) * 4331251078385186354858295296 + (1392614093652508163834140625 : Int) * 55440013803330385342186179788800) * (1911724613907944322144351027200 : Int) = (12852901696338655545158791655783 : Int) * 55440013803330385342186179788800 * 4331251078385186354858295296 := rfl
  have hBridge77 : ((q11EdgeS002G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F04AtanValue.hi)) = N3.frac (12852901696338655545158791655783) (1911724613907944322144351027200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (277200069016651926710930898944000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7392233568814 : Int) * 277200069016651926710930898944000 ≤ (1863670745899568343729545719362287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94487245859204556090756103667712 rfl
  have hInt80 : (1863670745899568343729545719362287 : Int) * 1099511627776 < ((7392233568814 : Int)+1) * 277200069016651926710930898944000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182712823157447370620174795276287 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F04AtanValue.lo))) = N3.frac (7392233568814) 1099511627776 := root129_rdn_cert (7392233568814 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1911724613907944322144351027200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7392233569091 : Int)-1) * 1911724613907944322144351027200 < (12852901696338655545158791655783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301308618774973866748944580607 rfl
  have hInt84 : (12852901696338655545158791655783 : Int) * 1099511627776 ≤ (7392233569091 : Int) * 1911724613907944322144351027200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1610415995132970455395406446592 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F04AtanValue.hi))) = N3.frac (7392233569091) 1099511627776 := root129_rup_cert (7392233569091 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082F04.g.lo = N3.frac (3696116784407) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7392233568814 : Int) * 549755813888 = (3696116784407 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F04AtanValue.lo))) = q11EdgeS002G039082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082F04.g.hi = N3.frac (7392233569091) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7392233569091 : Int) * 1099511627776 = (7392233569091 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082F04AtanValue.hi))) = q11EdgeS002G039082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082F04.l.lo = N3.frac (2121839653911) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2121839653911 : Int) * 1099511627776 = (2121839653911 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.lo) = q11EdgeS002G039082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082F04.l.hi = N3.frac (2121839653951) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2121839653951 : Int) * 1099511627776 = (2121839653951 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082F04LogValue.hi) = q11EdgeS002G039082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082F04.a.lo = N3.frac (1693787497547) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1693787497547 : Int) * 1099511627776 = (1693787497547 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G039082F04AtanValue.lo = q11EdgeS002G039082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082F04.a.hi = N3.frac (1693787497549) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1693787497549 : Int) * 1099511627776 = (1693787497549 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G039082F04AtanValue.hi = q11EdgeS002G039082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082F04_exact : edge (q11EdgeS002G039082X + frequencyEdge 4) q11EdgeS002G039082Y = q11EdgeS002G039082F04 := by
  rw [q11EdgeS002G039082F04U_exact]
  exact q11EdgeS002G039082F04AtU_exact

end Li2Lean.P0.Q11Data
end
