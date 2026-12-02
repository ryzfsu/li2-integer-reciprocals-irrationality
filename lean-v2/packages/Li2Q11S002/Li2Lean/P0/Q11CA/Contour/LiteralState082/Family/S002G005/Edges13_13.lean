/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G005.Coordinates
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
def q11EdgeS002G005082F04U : Rat := ((1385031955854713473589 : Rat) / 200862558245140805000)
def q11EdgeS002G005082F04LogArgument : Rat := ((1919218187077401551410262194924574200540921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082F04AtanArgument : Rat := ((1385031955854713473589 : Rat) / 30077705010000000000)
theorem q11EdgeS002G005082F04U_exact : q11EdgeS002G005082X + frequencyEdge 4 = q11EdgeS002G005082F04U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 2 + (9 : Int) * 200862558245140805000) * (200862558245140805000 : Int) = (1385031955854713473589 : Int) * 200862558245140805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G005082X + frequencyEdge 4) = N3.frac (1385031955854713473589) (200862558245140805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082F04U = N3.frac (1385031955854713473589) (200862558245140805000) := rfl
  have hInt9 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1385031955854713473589 : Int) * 200862558245140805000 = (1385031955854713473589 : Int) * 200862558245140805000 := rfl
  have hBridge12 : (q11EdgeS002G005082X + frequencyEdge 4) = q11EdgeS002G005082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082F04LogArgument_exact : q11EdgeS002G005082F04U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082F04LogArgument := by
  have hBridge1 : q11EdgeS002G005082F04U = N3.frac (1385031955854713473589) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1385031955854713473589 : Int) * (1385031955854713473589 : Int) * (40345767304782582385052394276048025000000 : Int) = (1918313518738732972310162194924574200540921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082F04U * q11EdgeS002G005082F04U) = N3.frac (1918313518738732972310162194924574200540921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04U ^ 2) = (q11EdgeS002G005082F04U * q11EdgeS002G005082F04U) := pow_two q11EdgeS002G005082F04U
  have hBridge8 : (q11EdgeS002G005082F04U ^ 2) = N3.frac (1918313518738732972310162194924574200540921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt10 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6015541002000000 : Int) * (6015541002000000 : Int) * (1613830692191303295402095771041921 : Int) = (36186733546743164004000000000000 : Int) * 40172511649028161 * 40172511649028161 := rfl
  have hBridge14 : (q11EdgeS002G005082Y * q11EdgeS002G005082Y) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G005082Y ^ 2) = (q11EdgeS002G005082Y * q11EdgeS002G005082Y) := pow_two q11EdgeS002G005082Y
  have hBridge16 : (q11EdgeS002G005082Y ^ 2) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := hBridge15.trans hBridge14
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1918313518738732972310162194924574200540921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (1919218187077401551410262194924574200540921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082F04U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (1919218187077401551410262194924574200540921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082F04LogArgument = N3.frac (1919218187077401551410262194924574200540921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1919218187077401551410262194924574200540921 : Int) * 40345767304782582385052394276048025000000 = (1919218187077401551410262194924574200540921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082F04U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082F04AtanArgument_exact : q11EdgeS002G005082F04U / q11EdgeS002G005082Y = q11EdgeS002G005082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G005082F04U = N3.frac (1385031955854713473589) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1385031955854713473589 : Int) * 40172511649028161 * (30077705010000000000 : Int) = (1385031955854713473589 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082F04U / q11EdgeS002G005082Y) = N3.frac (1385031955854713473589) (30077705010000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082F04AtanArgument = N3.frac (1385031955854713473589) (30077705010000000000) := rfl
  have hInt10 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1385031955854713473589 : Int) * 30077705010000000000 = (1385031955854713473589 : Int) * 30077705010000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082F04U / q11EdgeS002G005082Y) = q11EdgeS002G005082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082F04LogK : Int := 6
def q11EdgeS002G005082F04LogDown : Rat := ((204308404525 : Rat) / 274877906944)
def q11EdgeS002G005082F04LogUp : Rat := ((817233618101 : Rat) / 1099511627776)
def q11EdgeS002G005082F04LogY : Rat := ((-70569502419 : Rat) / 479186311469)
theorem q11EdgeS002G005082F04LogK_exact : logRed q11EdgeS002G005082F04LogArgument = q11EdgeS002G005082F04LogK := by
  have hBridge1 : q11EdgeS002G005082F04LogArgument = N3.frac (1919218187077401551410262194924574200540921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17939713568294165315621219673153014022519 : Int) * 1919218187077401551410262194924574200540921 + (853378851147739496343427107643136805887515 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082F04LogArgument.num = (1919218187077401551410262194924574200540921 : Int) ∧ q11EdgeS002G005082F04LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (-17939713568294165315621219673153014022519) (853378851147739496343427107643136805887515) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1919218187077401551410262194924574200540921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1919218187077401551410262194924574200540921 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1919218187077401551410262194924574200540921 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40345767304782582385052394276048025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40345767304782582385052394276048025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40345767304782582385052394276048025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2582129107506085272643353233667073600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1919218187077401551410262194924574200540921 : Int) * 1 * (2582129107506085272643353233667073600000000 : Int) = (1919218187077401551410262194924574200540921 : Int) * 40345767304782582385052394276048025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082F04LogArgument / pow2z (6 : Int)) = N3.frac (1919218187077401551410262194924574200540921) (2582129107506085272643353233667073600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2582129107506085272643353233667073600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2582129107506085272643353233667073599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1919218187077401551410262194924574200540921 : Int) * 3 ≤ (4 : Int) * 2582129107506085272643353233667073600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4570861868792136436342626349894571798377237 rfl
  have hBridge42 : (q11EdgeS002G005082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2582129107506085272643353233667073600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2582129107506085272643353233667073599999999 rfl
  have hInt45 : (2 : Int) * 2582129107506085272643353233667073600000000 ≤ (1919218187077401551410262194924574200540921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593396346220034108944080117439575401622763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS002G005082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1919218187077401551410262194924574200540921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS002G005082F04LogDown_exact : rdn (q11EdgeS002G005082F04LogArgument / pow2z q11EdgeS002G005082F04LogK) = q11EdgeS002G005082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G005082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F04LogArgument = N3.frac (1919218187077401551410262194924574200540921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2582129107506085272643353233667073600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1919218187077401551410262194924574200540921 : Int) * 1 * (2582129107506085272643353233667073600000000 : Int) = (1919218187077401551410262194924574200540921 : Int) * 40345767304782582385052394276048025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F04LogArgument / pow2z q11EdgeS002G005082F04LogK) = N3.frac (1919218187077401551410262194924574200540921) (2582129107506085272643353233667073600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2582129107506085272643353233667073600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817233618100 : Int) * 2582129107506085272643353233667073600000000 ≤ (1919218187077401551410262194924574200540921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2255532766032620266395895813449748408221696 rfl
  have hInt18 : (1919218187077401551410262194924574200540921 : Int) * 1099511627776 < ((817233618100 : Int)+1) * 2582129107506085272643353233667073600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326596341473465006247457420217325191778303 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082F04LogArgument / pow2z q11EdgeS002G005082F04LogK)) = N3.frac (817233618100) 1099511627776 := root129_rdn_cert (817233618100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082F04LogDown = N3.frac (204308404525) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817233618100 : Int) * 274877906944 = (204308404525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082F04LogArgument / pow2z q11EdgeS002G005082F04LogK)) = q11EdgeS002G005082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082F04LogUp_exact : rup (q11EdgeS002G005082F04LogArgument / pow2z q11EdgeS002G005082F04LogK) = q11EdgeS002G005082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G005082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F04LogArgument = N3.frac (1919218187077401551410262194924574200540921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2582129107506085272643353233667073600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1919218187077401551410262194924574200540921 : Int) * 1 * (2582129107506085272643353233667073600000000 : Int) = (1919218187077401551410262194924574200540921 : Int) * 40345767304782582385052394276048025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F04LogArgument / pow2z q11EdgeS002G005082F04LogK) = N3.frac (1919218187077401551410262194924574200540921) (2582129107506085272643353233667073600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2582129107506085272643353233667073600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817233618101 : Int)-1) * 2582129107506085272643353233667073600000000 < (1919218187077401551410262194924574200540921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255532766032620266395895813449748408221695 rfl
  have hInt18 : (1919218187077401551410262194924574200540921 : Int) * 1099511627776 ≤ (817233618101 : Int) * 2582129107506085272643353233667073600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326596341473465006247457420217325191778304 rfl
  have hBridge19 : (rup (q11EdgeS002G005082F04LogArgument / pow2z q11EdgeS002G005082F04LogK)) = N3.frac (817233618101) 1099511627776 := root129_rup_cert (817233618101 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082F04LogUp = N3.frac (817233618101) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817233618101 : Int) * 1099511627776 = (817233618101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082F04LogArgument / pow2z q11EdgeS002G005082F04LogK)) = q11EdgeS002G005082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082F04LogY_exact : logCoordinate q11EdgeS002G005082F04LogDown = q11EdgeS002G005082F04LogY := by
  have hBridge1 : q11EdgeS002G005082F04LogDown = N3.frac (204308404525) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((204308404525 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-70569502419 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082F04LogDown - (1 : Rat)) = N3.frac (-70569502419) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((204308404525 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (479186311469 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082F04LogDown + (1 : Rat)) = N3.frac (479186311469) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-70569502419 : Int) * 274877906944 * (479186311469 : Int) = (-70569502419 : Int) * 274877906944 * (479186311469 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082F04LogDown - (1 : Rat)) / (q11EdgeS002G005082F04LogDown + (1 : Rat))) = N3.frac (-70569502419) (479186311469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082F04LogDown = ((q11EdgeS002G005082F04LogDown - (1 : Rat)) / (q11EdgeS002G005082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082F04LogDown = N3.frac (-70569502419) (479186311469) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt23 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-70569502419 : Int) * 479186311469 = (-70569502419 : Int) * 479186311469 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082F04LogDown = q11EdgeS002G005082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082F04LogH0 : Rat := ((247556521291581386350238117993621845717352379974109235626780876787386162707910609370028706477922822160823105227295541612 : Rat) / 245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385)
def q11EdgeS002G005082F04LogH1 : Rat := ((1084423361429999549850857664384385426045973002530596083393778881422719059785807834179014395817921 : Rat) / 3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355)
def q11EdgeS002G005082F04LogH2 : Rat := ((946906776023535772316631892002787253967226438657476176005003668401828192 : Rat) / 4661086364806989164975751960504985213344361518816956437070739512233352185)
def q11EdgeS002G005082F04LogH3 : Rat := ((589933405579502025431454904455916229411606119591 : Rat) / 4059834584178913954219352221998915796229474489117)
def q11EdgeS002G005082F04LogH4 : Rat := ((2570635224136907511981620 : Rat) / 22732332588827282612858139)
def q11EdgeS002G005082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082F04LogP1 : Rat := ((4980054671665246851561 : Rat) / 229619521099265480937961)
def q11EdgeS002G005082F04LogP2 : Rat := ((24800944532774849622411356756373823168136721 : Rat) / 52725124469856025379472106779206698652330837521)
def q11EdgeS002G005082F04LogP3 : Rat := ((123510059682156052719579728384221251837595326964433302980040271481 : Rat) / 12106717830667504324612342754558403151543796152771315420962959772034681)
def q11EdgeS002G005082F04LogP4 : Rat := ((615086849717774704036730797940732273838006674952784698330003395991109927178722948631841 : Rat) / 2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441)
def q11EdgeS002G005082F04LogP5 : Rat := ((3063166139416863536775087349133864702116811646377348571628101650544921601086392880350390256305341557765153801 : Rat) / 638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801)
def q11EdgeS002G005082F04LogP6 : Rat := ((15254734842689750102541685677836320712450916500576075062531893728281681629635366093450407173397686727503550807273454248552181933361 : Rat) / 146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761)
theorem q11EdgeS002G005082F04LogH6_exact : hsum (q11EdgeS002G005082F04LogY ^ 2) 6 0 = q11EdgeS002G005082F04LogH6 := by
  have hBridge1 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt2 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge6 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge8 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082F04LogH5_exact : hsum (q11EdgeS002G005082F04LogY ^ 2) 5 1 = q11EdgeS002G005082F04LogH5 := by
  have hBridge1 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt2 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge6 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge8 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4980054671665246851561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 229619521099265480937961 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH6)) = q11EdgeS002G005082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 5 0 q11EdgeS002G005082F04LogH6 q11EdgeS002G005082F04LogH5 q11EdgeS002G005082F04LogH6_exact hBridge32
theorem q11EdgeS002G005082F04LogH4_exact : hsum (q11EdgeS002G005082F04LogY ^ 2) 4 2 = q11EdgeS002G005082F04LogH4 := by
  have hBridge1 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt2 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge6 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge8 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F04LogH4 = N3.frac (2570635224136907511981620) (22732332588827282612858139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2525814732091920290317571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4980054671665246851561 : Int) * (1 : Int) * (2525814732091920290317571 : Int) = (4980054671665246851561 : Int) * 229619521099265480937961 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH5) = N3.frac (4980054671665246851561) (2525814732091920290317571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2525814732091920290317571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22732332588827282612858139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2525814732091920290317571 + (4980054671665246851561 : Int) * 9) * (22732332588827282612858139 : Int) = (2570635224136907511981620 : Int) * 9 * 2525814732091920290317571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH5)) = N3.frac (2570635224136907511981620) (22732332588827282612858139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22732332588827282612858139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22732332588827282612858139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2570635224136907511981620 : Int) * 22732332588827282612858139 = (2570635224136907511981620 : Int) * 22732332588827282612858139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH5)) = q11EdgeS002G005082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 4 1 q11EdgeS002G005082F04LogH5 q11EdgeS002G005082F04LogH4 q11EdgeS002G005082F04LogH5_exact hBridge32
theorem q11EdgeS002G005082F04LogH3_exact : hsum (q11EdgeS002G005082F04LogY ^ 2) 3 3 = q11EdgeS002G005082F04LogH3 := by
  have hBridge1 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt2 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge6 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge8 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F04LogH3 = N3.frac (589933405579502025431454904455916229411606119591) (4059834584178913954219352221998915796229474489117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F04LogH4 = N3.frac (2570635224136907511981620) (22732332588827282612858139) := rfl
  have hInt19 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22732332588827282612858139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (579976369168416279174193174571273685175639212731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4980054671665246851561 : Int) * (2570635224136907511981620 : Int) * (579976369168416279174193174571273685175639212731 : Int) = (1422433773012249465323104269234649176566700980 : Int) * 229619521099265480937961 * 22732332588827282612858139 := rfl
  have hBridge23 : ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH4) = N3.frac (1422433773012249465323104269234649176566700980) (579976369168416279174193174571273685175639212731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (579976369168416279174193174571273685175639212731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4059834584178913954219352221998915796229474489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 579976369168416279174193174571273685175639212731 + (1422433773012249465323104269234649176566700980 : Int) * 7) * (4059834584178913954219352221998915796229474489117 : Int) = (589933405579502025431454904455916229411606119591 : Int) * 7 * 579976369168416279174193174571273685175639212731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH4)) = N3.frac (589933405579502025431454904455916229411606119591) (4059834584178913954219352221998915796229474489117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4059834584178913954219352221998915796229474489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4059834584178913954219352221998915796229474489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (589933405579502025431454904455916229411606119591 : Int) * 4059834584178913954219352221998915796229474489117 = (589933405579502025431454904455916229411606119591 : Int) * 4059834584178913954219352221998915796229474489117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH4)) = q11EdgeS002G005082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 3 2 q11EdgeS002G005082F04LogH4 q11EdgeS002G005082F04LogH3 q11EdgeS002G005082F04LogH4_exact hBridge32
theorem q11EdgeS002G005082F04LogH2_exact : hsum (q11EdgeS002G005082F04LogY ^ 2) 2 4 = q11EdgeS002G005082F04LogH2 := by
  have hBridge1 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt2 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge6 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge8 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F04LogH2 = N3.frac (946906776023535772316631892002787253967226438657476176005003668401828192) (4661086364806989164975751960504985213344361518816956437070739512233352185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F04LogH3 = N3.frac (589933405579502025431454904455916229411606119591) (4059834584178913954219352221998915796229474489117) := rfl
  have hInt19 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4059834584178913954219352221998915796229474489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (932217272961397832995150392100997042668872303763391287414147902446670437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4980054671665246851561 : Int) * (589933405579502025431454904455916229411606119591 : Int) * (932217272961397832995150392100997042668872303763391287414147902446670437 : Int) = (2937900612427587864296299980358042259670826978816977718171153191031551 : Int) * 229619521099265480937961 * 4059834584178913954219352221998915796229474489117 := rfl
  have hBridge23 : ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH3) = N3.frac (2937900612427587864296299980358042259670826978816977718171153191031551) (932217272961397832995150392100997042668872303763391287414147902446670437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (932217272961397832995150392100997042668872303763391287414147902446670437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4661086364806989164975751960504985213344361518816956437070739512233352185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 932217272961397832995150392100997042668872303763391287414147902446670437 + (2937900612427587864296299980358042259670826978816977718171153191031551 : Int) * 5) * (4661086364806989164975751960504985213344361518816956437070739512233352185 : Int) = (946906776023535772316631892002787253967226438657476176005003668401828192 : Int) * 5 * 932217272961397832995150392100997042668872303763391287414147902446670437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH3)) = N3.frac (946906776023535772316631892002787253967226438657476176005003668401828192) (4661086364806989164975751960504985213344361518816956437070739512233352185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4661086364806989164975751960504985213344361518816956437070739512233352185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4661086364806989164975751960504985213344361518816956437070739512233352185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (946906776023535772316631892002787253967226438657476176005003668401828192 : Int) * 4661086364806989164975751960504985213344361518816956437070739512233352185 = (946906776023535772316631892002787253967226438657476176005003668401828192 : Int) * 4661086364806989164975751960504985213344361518816956437070739512233352185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH3)) = q11EdgeS002G005082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 2 3 q11EdgeS002G005082F04LogH3 q11EdgeS002G005082F04LogH2 q11EdgeS002G005082F04LogH3_exact hBridge32
theorem q11EdgeS002G005082F04LogH1_exact : hsum (q11EdgeS002G005082F04LogY ^ 2) 1 5 = q11EdgeS002G005082F04LogH1 := by
  have hBridge1 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt2 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge6 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge8 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F04LogH1 = N3.frac (1084423361429999549850857664384385426045973002530596083393778881422719059785807834179014395817921) (3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F04LogH2 = N3.frac (946906776023535772316631892002787253967226438657476176005003668401828192) (4661086364806989164975751960504985213344361518816956437070739512233352185) := rfl
  have hInt19 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4661086364806989164975751960504985213344361518816956437070739512233352185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070276418889297089209860256422811193690504784224328910910634737330783997252120865286981048794785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4980054671665246851561 : Int) * (946906776023535772316631892002787253967226438657476176005003668401828192 : Int) * (1070276418889297089209860256422811193690504784224328910910634737330783997252120865286981048794785 : Int) = (4715647513567486880332469320524744118489406102089057494381381363978354177895656297344449007712 : Int) * 229619521099265480937961 * 4661086364806989164975751960504985213344361518816956437070739512233352185 := rfl
  have hBridge23 : ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH2) = N3.frac (4715647513567486880332469320524744118489406102089057494381381363978354177895656297344449007712) (1070276418889297089209860256422811193690504784224328910910634737330783997252120865286981048794785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1070276418889297089209860256422811193690504784224328910910634737330783997252120865286981048794785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1070276418889297089209860256422811193690504784224328910910634737330783997252120865286981048794785 + (4715647513567486880332469320524744118489406102089057494381381363978354177895656297344449007712 : Int) * 3) * (3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355 : Int) = (1084423361429999549850857664384385426045973002530596083393778881422719059785807834179014395817921 : Int) * 3 * 1070276418889297089209860256422811193690504784224328910910634737330783997252120865286981048794785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH2)) = N3.frac (1084423361429999549850857664384385426045973002530596083393778881422719059785807834179014395817921) (3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1084423361429999549850857664384385426045973002530596083393778881422719059785807834179014395817921 : Int) * 3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355 = (1084423361429999549850857664384385426045973002530596083393778881422719059785807834179014395817921 : Int) * 3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH2)) = q11EdgeS002G005082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 1 4 q11EdgeS002G005082F04LogH2 q11EdgeS002G005082F04LogH1 q11EdgeS002G005082F04LogH2_exact hBridge32
theorem q11EdgeS002G005082F04LogH0_exact : hsum (q11EdgeS002G005082F04LogY ^ 2) 0 6 = q11EdgeS002G005082F04LogH0 := by
  have hBridge1 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt2 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge6 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge8 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F04LogH0 = N3.frac (247556521291581386350238117993621845717352379974109235626780876787386162707910609370028706477922822160823105227295541612) (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F04LogH1 = N3.frac (1084423361429999549850857664384385426045973002530596083393778881422719059785807834179014395817921) (3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355) := rfl
  have hInt19 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4980054671665246851561 : Int) * (1084423361429999549850857664384385426045973002530596083393778881422719059785807834179014395817921 : Int) * (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 : Int) = (1800162542384133241571054876035179769597277106653135663565259660273558791949238923656642960262612677878319196890208227 : Int) * 229619521099265480937961 * 3210829256667891267629580769268433581071514352672986732731904211992351991756362595860943146384355 := rfl
  have hBridge23 : ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH1) = N3.frac (1800162542384133241571054876035179769597277106653135663565259660273558791949238923656642960262612677878319196890208227) (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 + (1800162542384133241571054876035179769597277106653135663565259660273558791949238923656642960262612677878319196890208227 : Int) * 1) * (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 : Int) = (247556521291581386350238117993621845717352379974109235626780876787386162707910609370028706477922822160823105227295541612 : Int) * 1 * 245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH1)) = N3.frac (247556521291581386350238117993621845717352379974109235626780876787386162707910609370028706477922822160823105227295541612) (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247556521291581386350238117993621845717352379974109235626780876787386162707910609370028706477922822160823105227295541612 : Int) * 245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 = (247556521291581386350238117993621845717352379974109235626780876787386162707910609370028706477922822160823105227295541612 : Int) * 245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082F04LogY ^ 2) * q11EdgeS002G005082F04LogH1)) = q11EdgeS002G005082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 0 5 q11EdgeS002G005082F04LogH1 q11EdgeS002G005082F04LogH0 q11EdgeS002G005082F04LogH1_exact hBridge32
theorem q11EdgeS002G005082F04LogP0_exact : (q11EdgeS002G005082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082F04LogP0 := by
  have hBridge1 : q11EdgeS002G005082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082F04LogP1_exact : (q11EdgeS002G005082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082F04LogP1 := by
  have hBridge1 : q11EdgeS002G005082F04LogP1 = N3.frac (4980054671665246851561) (229619521099265480937961) := rfl
  have hBridge2 : q11EdgeS002G005082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt4 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge8 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge10 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4980054671665246851561 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 1 * 229619521099265480937961 := rfl
  have hBridge15 : (q11EdgeS002G005082F04LogP0 * (q11EdgeS002G005082F04LogY ^ 2)) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4980054671665246851561 : Int) * 229619521099265480937961 = (4980054671665246851561 : Int) * 229619521099265480937961 := rfl
  have hBridge19 : (q11EdgeS002G005082F04LogP0 * (q11EdgeS002G005082F04LogY ^ 2)) = q11EdgeS002G005082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 0 q11EdgeS002G005082F04LogP0 q11EdgeS002G005082F04LogP1 q11EdgeS002G005082F04LogP0_exact hBridge19
theorem q11EdgeS002G005082F04LogP2_exact : (q11EdgeS002G005082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082F04LogP2 := by
  have hBridge1 : q11EdgeS002G005082F04LogP2 = N3.frac (24800944532774849622411356756373823168136721) (52725124469856025379472106779206698652330837521) := rfl
  have hBridge2 : q11EdgeS002G005082F04LogP1 = N3.frac (4980054671665246851561) (229619521099265480937961) := rfl
  have hBridge3 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt4 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge8 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge10 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge9.trans hBridge8
  have hInt11 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52725124469856025379472106779206698652330837521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4980054671665246851561 : Int) * (4980054671665246851561 : Int) * (52725124469856025379472106779206698652330837521 : Int) = (24800944532774849622411356756373823168136721 : Int) * 229619521099265480937961 * 229619521099265480937961 := rfl
  have hBridge15 : (q11EdgeS002G005082F04LogP1 * (q11EdgeS002G005082F04LogY ^ 2)) = N3.frac (24800944532774849622411356756373823168136721) (52725124469856025379472106779206698652330837521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52725124469856025379472106779206698652330837521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52725124469856025379472106779206698652330837521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24800944532774849622411356756373823168136721 : Int) * 52725124469856025379472106779206698652330837521 = (24800944532774849622411356756373823168136721 : Int) * 52725124469856025379472106779206698652330837521 := rfl
  have hBridge19 : (q11EdgeS002G005082F04LogP1 * (q11EdgeS002G005082F04LogY ^ 2)) = q11EdgeS002G005082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 1 q11EdgeS002G005082F04LogP1 q11EdgeS002G005082F04LogP2 q11EdgeS002G005082F04LogP1_exact hBridge19
theorem q11EdgeS002G005082F04LogP3_exact : (q11EdgeS002G005082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082F04LogP3 := by
  have hBridge1 : q11EdgeS002G005082F04LogP3 = N3.frac (123510059682156052719579728384221251837595326964433302980040271481) (12106717830667504324612342754558403151543796152771315420962959772034681) := rfl
  have hBridge2 : q11EdgeS002G005082F04LogP2 = N3.frac (24800944532774849622411356756373823168136721) (52725124469856025379472106779206698652330837521) := rfl
  have hBridge3 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt4 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge8 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge10 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge9.trans hBridge8
  have hInt11 : (52725124469856025379472106779206698652330837521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12106717830667504324612342754558403151543796152771315420962959772034681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24800944532774849622411356756373823168136721 : Int) * (4980054671665246851561 : Int) * (12106717830667504324612342754558403151543796152771315420962959772034681 : Int) = (123510059682156052719579728384221251837595326964433302980040271481 : Int) * 52725124469856025379472106779206698652330837521 * 229619521099265480937961 := rfl
  have hBridge15 : (q11EdgeS002G005082F04LogP2 * (q11EdgeS002G005082F04LogY ^ 2)) = N3.frac (123510059682156052719579728384221251837595326964433302980040271481) (12106717830667504324612342754558403151543796152771315420962959772034681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12106717830667504324612342754558403151543796152771315420962959772034681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12106717830667504324612342754558403151543796152771315420962959772034681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123510059682156052719579728384221251837595326964433302980040271481 : Int) * 12106717830667504324612342754558403151543796152771315420962959772034681 = (123510059682156052719579728384221251837595326964433302980040271481 : Int) * 12106717830667504324612342754558403151543796152771315420962959772034681 := rfl
  have hBridge19 : (q11EdgeS002G005082F04LogP2 * (q11EdgeS002G005082F04LogY ^ 2)) = q11EdgeS002G005082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 2 q11EdgeS002G005082F04LogP2 q11EdgeS002G005082F04LogP3 q11EdgeS002G005082F04LogP2_exact hBridge19
theorem q11EdgeS002G005082F04LogP4_exact : (q11EdgeS002G005082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082F04LogP4 := by
  have hBridge1 : q11EdgeS002G005082F04LogP4 = N3.frac (615086849717774704036730797940732273838006674952784698330003395991109927178722948631841) (2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441) := rfl
  have hBridge2 : q11EdgeS002G005082F04LogP3 = N3.frac (123510059682156052719579728384221251837595326964433302980040271481) (12106717830667504324612342754558403151543796152771315420962959772034681) := rfl
  have hBridge3 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt4 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge8 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge10 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge9.trans hBridge8
  have hInt11 : (12106717830667504324612342754558403151543796152771315420962959772034681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123510059682156052719579728384221251837595326964433302980040271481 : Int) * (4980054671665246851561 : Int) * (2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441 : Int) = (615086849717774704036730797940732273838006674952784698330003395991109927178722948631841 : Int) * 12106717830667504324612342754558403151543796152771315420962959772034681 * 229619521099265480937961 := rfl
  have hBridge15 : (q11EdgeS002G005082F04LogP3 * (q11EdgeS002G005082F04LogY ^ 2)) = N3.frac (615086849717774704036730797940732273838006674952784698330003395991109927178722948631841) (2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (615086849717774704036730797940732273838006674952784698330003395991109927178722948631841 : Int) * 2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441 = (615086849717774704036730797940732273838006674952784698330003395991109927178722948631841 : Int) * 2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441 := rfl
  have hBridge19 : (q11EdgeS002G005082F04LogP3 * (q11EdgeS002G005082F04LogY ^ 2)) = q11EdgeS002G005082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 3 q11EdgeS002G005082F04LogP3 q11EdgeS002G005082F04LogP4 q11EdgeS002G005082F04LogP3_exact hBridge19
theorem q11EdgeS002G005082F04LogP5_exact : (q11EdgeS002G005082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082F04LogP5 := by
  have hBridge1 : q11EdgeS002G005082F04LogP5 = N3.frac (3063166139416863536775087349133864702116811646377348571628101650544921601086392880350390256305341557765153801) (638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801) := rfl
  have hBridge2 : q11EdgeS002G005082F04LogP4 = N3.frac (615086849717774704036730797940732273838006674952784698330003395991109927178722948631841) (2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441) := rfl
  have hBridge3 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt4 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge8 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge10 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge9.trans hBridge8
  have hInt11 : (2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (615086849717774704036730797940732273838006674952784698330003395991109927178722948631841 : Int) * (4980054671665246851561 : Int) * (638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801 : Int) = (3063166139416863536775087349133864702116811646377348571628101650544921601086392880350390256305341557765153801 : Int) * 2779938750361810621324312354344964139455856582400854314053596720339698694161352896849301425441 * 229619521099265480937961 := rfl
  have hBridge15 : (q11EdgeS002G005082F04LogP4 * (q11EdgeS002G005082F04LogY ^ 2)) = N3.frac (3063166139416863536775087349133864702116811646377348571628101650544921601086392880350390256305341557765153801) (638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3063166139416863536775087349133864702116811646377348571628101650544921601086392880350390256305341557765153801 : Int) * 638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801 = (3063166139416863536775087349133864702116811646377348571628101650544921601086392880350390256305341557765153801 : Int) * 638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801 := rfl
  have hBridge19 : (q11EdgeS002G005082F04LogP4 * (q11EdgeS002G005082F04LogY ^ 2)) = q11EdgeS002G005082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 4 q11EdgeS002G005082F04LogP4 q11EdgeS002G005082F04LogP5 q11EdgeS002G005082F04LogP4_exact hBridge19
theorem q11EdgeS002G005082F04LogP6_exact : (q11EdgeS002G005082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082F04LogP6 := by
  have hBridge1 : q11EdgeS002G005082F04LogP6 = N3.frac (15254734842689750102541685677836320712450916500576075062531893728281681629635366093450407173397686727503550807273454248552181933361) (146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761) := rfl
  have hBridge2 : q11EdgeS002G005082F04LogP5 = N3.frac (3063166139416863536775087349133864702116811646377348571628101650544921601086392880350390256305341557765153801) (638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801) := rfl
  have hBridge3 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hInt4 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge8 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge10 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge9.trans hBridge8
  have hInt11 : (638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3063166139416863536775087349133864702116811646377348571628101650544921601086392880350390256305341557765153801 : Int) * (4980054671665246851561 : Int) * (146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761 : Int) = (15254734842689750102541685677836320712450916500576075062531893728281681629635366093450407173397686727503550807273454248552181933361 : Int) * 638328204543369488593940423682043288175987280175210649255105499031461308872626936224343022123792751903752690988065801 * 229619521099265480937961 := rfl
  have hBridge15 : (q11EdgeS002G005082F04LogP5 * (q11EdgeS002G005082F04LogY ^ 2)) = N3.frac (15254734842689750102541685677836320712450916500576075062531893728281681629635366093450407173397686727503550807273454248552181933361) (146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15254734842689750102541685677836320712450916500576075062531893728281681629635366093450407173397686727503550807273454248552181933361 : Int) * 146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761 = (15254734842689750102541685677836320712450916500576075062531893728281681629635366093450407173397686727503550807273454248552181933361 : Int) * 146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761 := rfl
  have hBridge19 : (q11EdgeS002G005082F04LogP5 * (q11EdgeS002G005082F04LogY ^ 2)) = q11EdgeS002G005082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04LogY ^ 2) 5 q11EdgeS002G005082F04LogP5 q11EdgeS002G005082F04LogP6 q11EdgeS002G005082F04LogP5_exact hBridge19
def q11EdgeS002G005082F04LogPositive : QI := ⟨((4246519183237 : Rat) / 1099511627776), ((1061629795827 : Rat) / 274877906944)⟩
theorem q11EdgeS002G005082F04LogPositive_exact : logPos q11EdgeS002G005082F04LogArgument q11EdgeS002G005082F04LogK = q11EdgeS002G005082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082F04LogArgument q11EdgeS002G005082F04LogK q11EdgeS002G005082F04LogDown q11EdgeS002G005082F04LogUp q11EdgeS002G005082F04LogY q11EdgeS002G005082F04LogH0 q11EdgeS002G005082F04LogP6 q11EdgeS002G005082F04LogPositive
    q11EdgeS002G005082F04LogDown_exact q11EdgeS002G005082F04LogUp_exact q11EdgeS002G005082F04LogY_exact q11EdgeS002G005082F04LogH0_exact q11EdgeS002G005082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F04LogDown = N3.frac (204308404525) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G005082F04LogUp = N3.frac (817233618101) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082F04LogY = N3.frac (-70569502419) (479186311469) := rfl
  have hBridge7 : q11EdgeS002G005082F04LogH0 = N3.frac (247556521291581386350238117993621845717352379974109235626780876787386162707910609370028706477922822160823105227295541612) (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385) := rfl
  have hBridge8 : q11EdgeS002G005082F04LogP6 = N3.frac (15254734842689750102541685677836320712450916500576075062531893728281681629635366093450407173397686727503550807273454248552181933361) (146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (204308404525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204308404524 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (479186311469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479186311468 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-70569502419 : Int) * 1 < (0 : Int) * 479186311469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70569502418 rfl
  have hBridge16 : q11EdgeS002G005082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G005082F04LogY) = N3.frac (70569502419) (479186311469) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-70569502419) (479186311469))
  have hInt18 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-70569502419 : Int) * (247556521291581386350238117993621845717352379974109235626780876787386162707910609370028706477922822160823105227295541612 : Int) * (117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565 : Int) = (-17469940528125477648378502448976904267921943568858308860934354065630388757903025338374004867893215568573512931368724268615949159428 : Int) * 479186311469 * 245756358749197253108667063117586665947755102867456099963215617127112603915961370446372063517660209482944786030405333385 := rfl
  have hBridge22 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogH0) = N3.frac (-17469940528125477648378502448976904267921943568858308860934354065630388757903025338374004867893215568573512931368724268615949159428) (117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17469940528125477648378502448976904267921943568858308860934354065630388757903025338374004867893215568573512931368724268615949159428 : Int) * (117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565 : Int) = (-34939881056250955296757004897953808535843887137716617721868708131260777515806050676748009735786431137147025862737448537231898318856 : Int) * 1 * 117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogH0)) = N3.frac (-34939881056250955296757004897953808535843887137716617721868708131260777515806050676748009735786431137147025862737448537231898318856) (117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70235591525961559266283797917285778577039979288495355182700033894666178332636851256475394414102150002710931485793604736836943249815321063528859279626909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70569502419 : Int) * (15254734842689750102541685677836320712450916500576075062531893728281681629635366093450407173397686727503550807273454248552181933361 : Int) * (70235591525961559266283797917285778577039979288495355182700033894666178332636851256475394414102150002710931485793604736836943249815321063528859279626909 : Int) = (1076519047382397904327820985490407889203364755406170344018870050722625060475940829619699089079623005965566022524973432387689030194047186300259 : Int) * 479186311469 * 146572616631402481917218277752743246271497511094725371817380305991910555271331198011249245696474525899101443319642383982719124799706666771761 := rfl
  have hBridge32 : ((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) = N3.frac (1076519047382397904327820985490407889203364755406170344018870050722625060475940829619699089079623005965566022524973432387689030194047186300259) (70235591525961559266283797917285778577039979288495355182700033894666178332636851256475394414102150002710931485793604736836943249815321063528859279626909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (479186311469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-70569502419 : Int) * (-70569502419 : Int) * (229619521099265480937961 : Int) = (4980054671665246851561 : Int) * 479186311469 * 479186311469 := rfl
  have hBridge37 : (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) = N3.frac (4980054671665246851561) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G005082F04LogY ^ 2) = (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogY) := pow_two q11EdgeS002G005082F04LogY
  have hBridge39 : (q11EdgeS002G005082F04LogY ^ 2) = N3.frac (4980054671665246851561) (229619521099265480937961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 229619521099265480937961 - (4980054671665246851561 : Int) * 1) * (229619521099265480937961 : Int) = (224639466427600234086400 : Int) * 1 * 229619521099265480937961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2)) = N3.frac (224639466427600234086400) (229619521099265480937961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (70235591525961559266283797917285778577039979288495355182700033894666178332636851256475394414102150002710931485793604736836943249815321063528859279626909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229619521099265480937961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (68712301676642403219354799354598008568794218621434438599049545610701401690605852921131073927322371921786932585196277982338080478727520520639067298201600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (224639466427600234086400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1076519047382397904327820985490407889203364755406170344018870050722625060475940829619699089079623005965566022524973432387689030194047186300259 : Int) * 229619521099265480937961 * (68712301676642403219354799354598008568794218621434438599049545610701401690605852921131073927322371921786932585196277982338080478727520520639067298201600 : Int) = (1076519047382397904327820985490407889203364755406170344018870050722625060475940829619699089079623005965566022524973432387689030194047186300259 : Int) * 70235591525961559266283797917285778577039979288495355182700033894666178332636851256475394414102150002710931485793604736836943249815321063528859279626909 * (224639466427600234086400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) / ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2))) = N3.frac (1076519047382397904327820985490407889203364755406170344018870050722625060475940829619699089079623005965566022524973432387689030194047186300259) (68712301676642403219354799354598008568794218621434438599049545610701401690605852921131073927322371921786932585196277982338080478727520520639067298201600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (68712301676642403219354799354598008568794218621434438599049545610701401690605852921131073927322371921786932585196277982338080478727520520639067298201600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34356150838321201609677399677299004284397109310717219299524772805350700845302926460565536963661185960893466292598138991169040239363760260319533649100800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1076519047382397904327820985490407889203364755406170344018870050722625060475940829619699089079623005965566022524973432387689030194047186300259 : Int) * (34356150838321201609677399677299004284397109310717219299524772805350700845302926460565536963661185960893466292598138991169040239363760260319533649100800 : Int) = (1076519047382397904327820985490407889203364755406170344018870050722625060475940829619699089079623005965566022524973432387689030194047186300259 : Int) * 1 * 68712301676642403219354799354598008568794218621434438599049545610701401690605852921131073927322371921786932585196277982338080478727520520639067298201600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) / ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2)))) = N3.frac (1076519047382397904327820985490407889203364755406170344018870050722625060475940829619699089079623005965566022524973432387689030194047186300259) (34356150838321201609677399677299004284397109310717219299524772805350700845302926460565536963661185960893466292598138991169040239363760260319533649100800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G005082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G005082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G005082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G005082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817233618101 : Int) * 274877906944 - (204308404525 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G005082F04LogUp - q11EdgeS002G005082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817233618100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (204308404525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (817233618100 : Int) = (1 : Int) * 1099511627776 * (204308404525 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G005082F04LogUp - q11EdgeS002G005082F04LogDown) / q11EdgeS002G005082F04LogDown) = N3.frac (1) (817233618100) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34356150838321201609677399677299004284397109310717219299524772805350700845302926460565536963661185960893466292598138991169040239363760260319533649100800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-34939881056250955296757004897953808535843887137716617721868708131260777515806050676748009735786431137147025862737448537231898318856 : Int) * 34356150838321201609677399677299004284397109310717219299524772805350700845302926460565536963661185960893466292598138991169040239363760260319533649100800 - (1076519047382397904327820985490407889203364755406170344018870050722625060475940829619699089079623005965566022524973432387689030194047186300259 : Int) * 117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565) * (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 : Int) = (-784887623834895154494169286924506747412982661496877291108360209386913119232616664348162310777598337981337453732791757651057220907646311116928456050435783 : Int) * 117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565 * 34356150838321201609677399677299004284397109310717219299524772805350700845302926460565536963661185960893466292598138991169040239363760260319533649100800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) / ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2))))) = N3.frac (-784887623834895154494169286924506747412982661496877291108360209386913119232616664348162310777598337981337453732791757651057220907646311116928456050435783) (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G005082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-784887623834895154494169286924506747412982661496877291108360209386913119232616664348162310777598337981337453732791757651057220907646311116928456050435783 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600) * (50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000 : Int) = (194876096630865924974039866432928364145078281094847104364561050484805386968186213967322347377007890985766352075223831837657564756918149342029467277449843959553669712789 : Int) * 2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) / ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2))))) + ((q11EdgeS002G005082F04LogK : Rat) * L2.lo)) = N3.frac (194876096630865924974039866432928364145078281094847104364561050484805386968186213967322347377007890985766352075223831837657564756918149342029467277449843959553669712789) (50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34356150838321201609677399677299004284397109310717219299524772805350700845302926460565536963661185960893466292598138991169040239363760260319533649100800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-34939881056250955296757004897953808535843887137716617721868708131260777515806050676748009735786431137147025862737448537231898318856 : Int) * 34356150838321201609677399677299004284397109310717219299524772805350700845302926460565536963661185960893466292598138991169040239363760260319533649100800 + (1076519047382397904327820985490407889203364755406170344018870050722625060475940829619699089079623005965566022524973432387689030194047186300259 : Int) * 117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565) * (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 : Int) = (-784887623669111221197280009658022315647459846559559118775809976408007131421332405034867423016164678263075510814094590182211312319942200467045189360195897 : Int) * 117763083069080138181848963810485366280442232803978953740657438151477631184709494359287335189833776923402167682095370187743394092565 * 34356150838321201609677399677299004284397109310717219299524772805350700845302926460565536963661185960893466292598138991169040239363760260319533649100800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) / ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2))))) = N3.frac (-784887623669111221197280009658022315647459846559559118775809976408007131421332405034867423016164678263075510814094590182211312319942200467045189360195897) (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817233618100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-784887623669111221197280009658022315647459846559559118775809976408007131421332405034867423016164678263075510814094590182211312319942200467045189360195897 : Int) * 817233618100 + (1 : Int) * 2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600) * (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 : Int) = (-784887623665874174218349894443339421565043704543168203228224005304081239821974074666778610129548130560628624263296690615810622785802224417972509220968761 : Int) * 2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 * 817233618100 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) / ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2))))) + ((q11EdgeS002G005082F04LogUp - q11EdgeS002G005082F04LogDown) / q11EdgeS002G005082F04LogDown)) = N3.frac (-784887623665874174218349894443339421565043704543168203228224005304081239821974074666778610129548130560628624263296690615810622785802224417972509220968761) (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G005082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-784887623665874174218349894443339421565043704543168203228224005304081239821974074666778610129548130560628624263296690615810622785802224417972509220968761 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600) * (50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000 : Int) = (194876096634089744330799737613815047055837442387965032447208901829569776668637550536487686359372167098236790222705874816882330144434636976933871792145070232904721511531 : Int) * 2645423614550732523945159775152023329898577416925225886063407506012003965088325337463546346201911318988796904530056702320016098431009540044604090980761600 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) / ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2))))) + ((q11EdgeS002G005082F04LogUp - q11EdgeS002G005082F04LogDown) / q11EdgeS002G005082F04LogDown)) + ((q11EdgeS002G005082F04LogK : Rat) * L2.hi)) = N3.frac (194876096634089744330799737613815047055837442387965032447208901829569776668637550536487686359372167098236790222705874816882330144434636976933871792145070232904721511531) (50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246519183237 : Int) * 50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000 ≤ (194876096630865924974039866432928364145078281094847104364561050484805386968186213967322347377007890985766352075223831837657564756918149342029467277449843959553669712789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9789708016347817029116244213381912501336467710883920944429441319577691295695490810585203289348415799661713838865436763422638795694021177463096982056492342903794827264 rfl
  have hInt115 : (194876096630865924974039866432928364145078281094847104364561050484805386968186213967322347377007890985766352075223831837657564756918149342029467277449843959553669712789 : Int) * 1099511627776 < ((4246519183237 : Int)+1) * 50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40667743127884599580555534945248903574915085193726252968828300723192770074549972321577774810511037763814789619730920626409211226259743548119103849943507657096205172735 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) / ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2))))) + ((q11EdgeS002G005082F04LogK : Rat) * L2.lo))) = N3.frac (4246519183237) 1099511627776 := root129_rdn_cert (4246519183237 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246519183308 : Int)-1) * 50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000 < (194876096634089744330799737613815047055837442387965032447208901829569776668637550536487686359372167098236790222705874816882330144434636976933871792145070232904721511531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22394996526901885604879769319191964464353936868813439287152193068103508416330145737349321713471366574213503554534761275149886750848692491220591090913785859412963885055 rfl
  have hInt119 : (194876096634089744330799737613815047055837442387965032447208901829569776668637550536487686359372167098236790222705874816882330144434636976933871792145070232904721511531 : Int) * 1099511627776 ≤ (4246519183308 : Int) * 50457451144232416609671779158630816076251552904610173913257742042770461370245463132162978099859453563476503458596357389831850021953764725582200832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28062454617330531004792009839438851611897616035796734626105548974666952953915317394813656386388086989262999904061596114681963271105072234361609741086214140587036114944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) / ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2))))) + ((q11EdgeS002G005082F04LogUp - q11EdgeS002G005082F04LogDown) / q11EdgeS002G005082F04LogDown)) + ((q11EdgeS002G005082F04LogK : Rat) * L2.hi))) = N3.frac (4246519183308) 1099511627776 := root129_rup_cert (4246519183308 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G005082F04LogPositive.lo = N3.frac (4246519183237) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G005082F04LogPositive.hi = N3.frac (1061629795827) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246519183237 : Int) * 1099511627776 = (4246519183237 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) / ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2))))) + ((q11EdgeS002G005082F04LogK : Rat) * L2.lo))) = q11EdgeS002G005082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246519183308 : Int) * 274877906944 = (1061629795827 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G005082F04LogY * q11EdgeS002G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F04LogY) * q11EdgeS002G005082F04LogP6) / ((1 : Rat) - (q11EdgeS002G005082F04LogY ^ 2))))) + ((q11EdgeS002G005082F04LogUp - q11EdgeS002G005082F04LogDown) / q11EdgeS002G005082F04LogDown)) + ((q11EdgeS002G005082F04LogK : Rat) * L2.hi))) = q11EdgeS002G005082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G005082F04LogValue : QI := ⟨((4246519183237 : Rat) / 1099511627776), ((1061629795827 : Rat) / 274877906944)⟩
theorem q11EdgeS002G005082F04LogValue_exact : logI q11EdgeS002G005082F04LogArgument = q11EdgeS002G005082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082F04LogArgument q11EdgeS002G005082F04LogK q11EdgeS002G005082F04LogPositive q11EdgeS002G005082F04LogValue q11EdgeS002G005082F04LogK_exact q11EdgeS002G005082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F04LogArgument = N3.frac (1919218187077401551410262194924574200540921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (1919218187077401551410262194924574200540921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1919218187077401551410262194924574200540920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082F04LogPositive.lo = N3.frac (4246519183237) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G005082F04LogPositive.hi = N3.frac (1061629795827) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G005082F04LogValue.lo = N3.frac (4246519183237) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G005082F04LogValue.hi = N3.frac (1061629795827) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4246519183237 : Int) * 1099511627776 = (4246519183237 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G005082F04LogPositive.lo = q11EdgeS002G005082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1061629795827 : Int) * 274877906944 = (1061629795827 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G005082F04LogPositive.hi = q11EdgeS002G005082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082F04AtanMagnitude : Rat := ((1385031955854713473589 : Rat) / 30077705010000000000)
def q11EdgeS002G005082F04AtanReduced : Rat := ((30077705010000000000 : Rat) / 1385031955854713473589)
def q11EdgeS002G005082F04AtanRatio : Rat := ((30077705010000000000 : Rat) / 1385031955854713473589)
def q11EdgeS002G005082F04AtanDown : Rat := ((5969318299 : Rat) / 274877906944)
def q11EdgeS002G005082F04AtanUp : Rat := ((23877273197 : Rat) / 1099511627776)
def q11EdgeS002G005082F04AtanIndex : Nat := 0
theorem q11EdgeS002G005082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082F04AtanArgument = q11EdgeS002G005082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082F04AtanArgument = N3.frac (1385031955854713473589) (30077705010000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (0 : Int) * 30077705010000000000 ≤ (1385031955854713473589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1385031955854713473589 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082F04AtanMagnitude = N3.frac (1385031955854713473589) (30077705010000000000) := rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1385031955854713473589 : Int) * 30077705010000000000 = (1385031955854713473589 : Int) * 30077705010000000000 := rfl
  have hBridge11 : q11EdgeS002G005082F04AtanArgument = q11EdgeS002G005082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082F04AtanMagnitude = q11EdgeS002G005082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G005082F04AtanMagnitude = N3.frac (1385031955854713473589) (30077705010000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (1 : Int) * 30077705010000000000 < (1385031955854713473589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1354954250844713473588 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1385031955854713473589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1385031955854713473589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30077705010000000000 * (1385031955854713473589 : Int) = (30077705010000000000 : Int) * 1 * (1385031955854713473589 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082F04AtanMagnitude) = N3.frac (30077705010000000000) (1385031955854713473589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082F04AtanReduced = N3.frac (30077705010000000000) (1385031955854713473589) := rfl
  have hInt14 : (1385031955854713473589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1385031955854713473589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30077705010000000000 : Int) * 1385031955854713473589 = (30077705010000000000 : Int) * 1385031955854713473589 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082F04AtanMagnitude) = q11EdgeS002G005082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082F04AtanIndex_exact : atIdx q11EdgeS002G005082F04AtanReduced = q11EdgeS002G005082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G005082F04AtanReduced = N3.frac (30077705010000000000) (1385031955854713473589) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1385031955854713473589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1385031955854713473588 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30077705010000000000 : Int) * 8 < (1 : Int) * 1385031955854713473589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1144410315774713473588 rfl
  have hBridge13 : q11EdgeS002G005082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082F04AtanIndex]
theorem q11EdgeS002G005082F04AtanRatio_exact : (q11EdgeS002G005082F04AtanReduced - (q11EdgeS002G005082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082F04AtanReduced * ((q11EdgeS002G005082F04AtanIndex : Rat) / 4)) = q11EdgeS002G005082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G005082F04AtanReduced = N3.frac (30077705010000000000) (1385031955854713473589) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1385031955854713473589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1385031955854713473589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30077705010000000000 : Int) * 1 - (0 : Int) * 1385031955854713473589) * (1385031955854713473589 : Int) = (30077705010000000000 : Int) * 1385031955854713473589 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082F04AtanReduced - ((q11EdgeS002G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (30077705010000000000) (1385031955854713473589) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1385031955854713473589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30077705010000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1385031955854713473589 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082F04AtanReduced * ((q11EdgeS002G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082F04AtanReduced * ((q11EdgeS002G005082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1385031955854713473589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1385031955854713473589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30077705010000000000 : Int) * 1 * (1385031955854713473589 : Int) = (30077705010000000000 : Int) * 1385031955854713473589 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082F04AtanReduced - ((q11EdgeS002G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082F04AtanReduced * ((q11EdgeS002G005082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30077705010000000000) (1385031955854713473589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082F04AtanRatio = N3.frac (30077705010000000000) (1385031955854713473589) := rfl
  have hInt35 : (1385031955854713473589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1385031955854713473589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30077705010000000000 : Int) * 1385031955854713473589 = (30077705010000000000 : Int) * 1385031955854713473589 := rfl
  have hBridge38 : ((q11EdgeS002G005082F04AtanReduced - ((q11EdgeS002G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082F04AtanReduced * ((q11EdgeS002G005082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082F04AtanDown_exact : rdn q11EdgeS002G005082F04AtanRatio = q11EdgeS002G005082F04AtanDown := by
  have hBridge1 : q11EdgeS002G005082F04AtanRatio = N3.frac (30077705010000000000) (1385031955854713473589) := rfl
  have hInt2 : 0 < (1385031955854713473589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23877273196 : Int) * 1385031955854713473589 ≤ (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178245064573316379556 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 < ((23877273196 : Int)+1) * 1385031955854713473589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206786891281397094032 rfl
  have hBridge5 : (rdn q11EdgeS002G005082F04AtanRatio) = N3.frac (23877273196) 1099511627776 := root129_rdn_cert (23877273196 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23877273196 : Int) * 274877906944 = (5969318299 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082F04AtanRatio) = q11EdgeS002G005082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082F04AtanUp_exact : rup q11EdgeS002G005082F04AtanRatio = q11EdgeS002G005082F04AtanUp := by
  have hBridge1 : q11EdgeS002G005082F04AtanRatio = N3.frac (30077705010000000000) (1385031955854713473589) := rfl
  have hInt2 : 0 < (1385031955854713473589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23877273197 : Int)-1) * 1385031955854713473589 < (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178245064573316379555 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 ≤ (23877273197 : Int) * 1385031955854713473589 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206786891281397094033 rfl
  have hBridge5 : (rup q11EdgeS002G005082F04AtanRatio) = N3.frac (23877273197) 1099511627776 := root129_rup_cert (23877273197 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082F04AtanUp = N3.frac (23877273197) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23877273197 : Int) * 1099511627776 = (23877273197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082F04AtanRatio) = q11EdgeS002G005082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082F04AtanH0 : Rat := ((1218807995934156551609520986748767052216002240013231615024556671391604024566212813377442161876955425763997041754379899 : Rat) / (495 * 2 ^ 380))
def q11EdgeS002G005082F04AtanH1 : Rat := ((5376253808701025448418665779413949009510740060955759633088126110809189626173792698279078695821 : Rat) / (495 * 2 ^ 304))
def q11EdgeS002G005082F04AtanH2 : Rat := ((42690175592860430133639452546132756109241477021942653004786555512082219 : Rat) / (495 * 2 ^ 228))
def q11EdgeS002G005082F04AtanH3 : Rat := ((564982856484437540295305202373516972798430793295 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G005082F04AtanH4 : Rat := ((830815806136464571329887 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G005082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082F04AtanP1 : Rat := ((35632760954776253401 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G005082F04AtanP2 : Rat := ((1269693653260227093871727578450564066801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G005082F04AtanP3 : Rat := ((45242690432418238808256753161588505889299865155376667440201 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G005082F04AtanP4 : Rat := ((1612121973129301787922853545392406456790343861765048408561539854248255990373601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G005082F04AtanP5 : Rat := ((57444356898458637106448295702149503191852216313393054421166069314647639906038302596021485036867001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G005082F04AtanP6 : Rat := ((2046901037563628844481392701427104119774577259253369495235982426168842211203430827165636760593198530552817573910920401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G005082F04AtanH6_exact : hsum (-q11EdgeS002G005082F04AtanDown ^ 2) 6 0 = q11EdgeS002G005082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge8 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (-35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082F04AtanH5_exact : hsum (-q11EdgeS002G005082F04AtanDown ^ 2) 5 1 = q11EdgeS002G005082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge8 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (-35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-35632760954776253401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH6)) = q11EdgeS002G005082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F04AtanDown ^ 2) 5 0 q11EdgeS002G005082F04AtanH6 q11EdgeS002G005082F04AtanH5 q11EdgeS002G005082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d73034a1a6f52c88 : q11EdgeS002G005082F04AtanH4 = N3.frac (830815806136464571329887) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanH4_exact : hsum (-q11EdgeS002G005082F04AtanDown ^ 2) 4 2 = q11EdgeS002G005082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge8 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (-35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F04AtanH4 = N3.frac (830815806136464571329887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d73034a1a6f52c88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-35632760954776253401 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-35632760954776253401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH5) = N3.frac (-35632760954776253401) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-35632760954776253401 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830815806136464571329887 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH5)) = N3.frac (830815806136464571329887) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830815806136464571329887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830815806136464571329887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH5)) = q11EdgeS002G005082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F04AtanDown ^ 2) 4 1 q11EdgeS002G005082F04AtanH5 q11EdgeS002G005082F04AtanH4 q11EdgeS002G005082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_273e3bb05d9e706c : q11EdgeS002G005082F04AtanH3 = N3.frac (564982856484437540295305202373516972798430793295) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanH3_exact : hsum (-q11EdgeS002G005082F04AtanDown ^ 2) 3 3 = q11EdgeS002G005082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge8 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (-35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F04AtanH3 = N3.frac (564982856484437540295305202373516972798430793295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_273e3bb05d9e706c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F04AtanH4 = N3.frac (830815806136464571329887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d73034a1a6f52c88
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-35632760954776253401 : Int) * (830815806136464571329887 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-29604261017510371968005932640443029876695687 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH4) = N3.frac (-29604261017510371968005932640443029876695687) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-29604261017510371968005932640443029876695687 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564982856484437540295305202373516972798430793295 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH4)) = N3.frac (564982856484437540295305202373516972798430793295) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564982856484437540295305202373516972798430793295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564982856484437540295305202373516972798430793295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH4)) = q11EdgeS002G005082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F04AtanDown ^ 2) 3 2 q11EdgeS002G005082F04AtanH4 q11EdgeS002G005082F04AtanH3 q11EdgeS002G005082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e476c078422a81b7 : q11EdgeS002G005082F04AtanH2 = N3.frac (42690175592860430133639452546132756109241477021942653004786555512082219) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanH2_exact : hsum (-q11EdgeS002G005082F04AtanDown ^ 2) 2 4 = q11EdgeS002G005082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge8 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (-35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F04AtanH2 = N3.frac (42690175592860430133639452546132756109241477021942653004786555512082219) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e476c078422a81b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F04AtanH3 = N3.frac (564982856484437540295305202373516972798430793295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_273e3bb05d9e706c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-35632760954776253401 : Int) * (564982856484437540295305202373516972798430793295 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-2875985581236660222619870341267775559951948672322761056312624535185 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH3) = N3.frac (-2875985581236660222619870341267775559951948672322761056312624535185) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-2875985581236660222619870341267775559951948672322761056312624535185 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42690175592860430133639452546132756109241477021942653004786555512082219 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH3)) = N3.frac (42690175592860430133639452546132756109241477021942653004786555512082219) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42690175592860430133639452546132756109241477021942653004786555512082219 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42690175592860430133639452546132756109241477021942653004786555512082219 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH3)) = q11EdgeS002G005082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F04AtanDown ^ 2) 2 3 q11EdgeS002G005082F04AtanH3 q11EdgeS002G005082F04AtanH2 q11EdgeS002G005082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d5483c0d0657229 : q11EdgeS002G005082F04AtanH1 = N3.frac (5376253808701025448418665779413949009510740060955759633088126110809189626173792698279078695821) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanH1_exact : hsum (-q11EdgeS002G005082F04AtanDown ^ 2) 1 5 = q11EdgeS002G005082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge8 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (-35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F04AtanH1 = N3.frac (5376253808701025448418665779413949009510740060955759633088126110809189626173792698279078695821) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1d5483c0d0657229
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F04AtanH2 = N3.frac (42690175592860430133639452546132756109241477021942653004786555512082219) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e476c078422a81b7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-35632760954776253401 : Int) * (42690175592860430133639452546132756109241477021942653004786555512082219 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-1521168822017819330030837986809335665136498322312068591284675486377005201416206045090376819 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH2) = N3.frac (-1521168822017819330030837986809335665136498322312068591284675486377005201416206045090376819) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-1521168822017819330030837986809335665136498322312068591284675486377005201416206045090376819 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5376253808701025448418665779413949009510740060955759633088126110809189626173792698279078695821 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH2)) = N3.frac (5376253808701025448418665779413949009510740060955759633088126110809189626173792698279078695821) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5376253808701025448418665779413949009510740060955759633088126110809189626173792698279078695821 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5376253808701025448418665779413949009510740060955759633088126110809189626173792698279078695821 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH2)) = q11EdgeS002G005082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F04AtanDown ^ 2) 1 4 q11EdgeS002G005082F04AtanH2 q11EdgeS002G005082F04AtanH1 q11EdgeS002G005082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ef7bc5c2bbf83439 : q11EdgeS002G005082F04AtanH0 = N3.frac (1218807995934156551609520986748767052216002240013231615024556671391604024566212813377442161876955425763997041754379899) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanH0_exact : hsum (-q11EdgeS002G005082F04AtanDown ^ 2) 0 6 = q11EdgeS002G005082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge8 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (-35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F04AtanH0 = N3.frac (1218807995934156551609520986748767052216002240013231615024556671391604024566212813377442161876955425763997041754379899) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ef7bc5c2bbf83439
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F04AtanH1 = N3.frac (5376253808701025448418665779413949009510740060955759633088126110809189626173792698279078695821) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1d5483c0d0657229
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-35632760954776253401 : Int) * (5376253808701025448418665779413949009510740060955759633088126110809189626173792698279078695821 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-191570766797649020361816349425999878652193666793141265093655802247992739482139913186700383546651873458011695737221 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH1) = N3.frac (-191570766797649020361816349425999878652193666793141265093655802247992739482139913186700383546651873458011695737221) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-191570766797649020361816349425999878652193666793141265093655802247992739482139913186700383546651873458011695737221 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218807995934156551609520986748767052216002240013231615024556671391604024566212813377442161876955425763997041754379899 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH1)) = N3.frac (1218807995934156551609520986748767052216002240013231615024556671391604024566212813377442161876955425763997041754379899) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218807995934156551609520986748767052216002240013231615024556671391604024566212813377442161876955425763997041754379899 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218807995934156551609520986748767052216002240013231615024556671391604024566212813377442161876955425763997041754379899 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082F04AtanDown ^ 2)) * q11EdgeS002G005082F04AtanH1)) = q11EdgeS002G005082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F04AtanDown ^ 2) 0 5 q11EdgeS002G005082F04AtanH1 q11EdgeS002G005082F04AtanH0 q11EdgeS002G005082F04AtanH1_exact hBridge33
theorem q11EdgeS002G005082F04AtanP0_exact : (q11EdgeS002G005082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G005082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_92503058c9e320c3 : q11EdgeS002G005082F04AtanP1 = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanP1_exact : (q11EdgeS002G005082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G005082F04AtanP1 = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_92503058c9e320c3
  have hBridge2 : q11EdgeS002G005082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge10 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (35632760954776253401 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F04AtanP0 * (q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35632760954776253401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (35632760954776253401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F04AtanP0 * (q11EdgeS002G005082F04AtanDown ^ 2)) = q11EdgeS002G005082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04AtanDown ^ 2) 0 q11EdgeS002G005082F04AtanP0 q11EdgeS002G005082F04AtanP1 q11EdgeS002G005082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_138741d3a8a1855a : q11EdgeS002G005082F04AtanP2 = N3.frac (1269693653260227093871727578450564066801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanP2_exact : (q11EdgeS002G005082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G005082F04AtanP2 = N3.frac (1269693653260227093871727578450564066801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_138741d3a8a1855a
  have hBridge2 : q11EdgeS002G005082F04AtanP1 = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_92503058c9e320c3
  have hBridge3 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge10 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35632760954776253401 : Int) * (35632760954776253401 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1269693653260227093871727578450564066801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F04AtanP1 * (q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (1269693653260227093871727578450564066801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1269693653260227093871727578450564066801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1269693653260227093871727578450564066801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F04AtanP1 * (q11EdgeS002G005082F04AtanDown ^ 2)) = q11EdgeS002G005082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04AtanDown ^ 2) 1 q11EdgeS002G005082F04AtanP1 q11EdgeS002G005082F04AtanP2 q11EdgeS002G005082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d825215cfa13121 : q11EdgeS002G005082F04AtanP3 = N3.frac (45242690432418238808256753161588505889299865155376667440201) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanP3_exact : (q11EdgeS002G005082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G005082F04AtanP3 = N3.frac (45242690432418238808256753161588505889299865155376667440201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8d825215cfa13121
  have hBridge2 : q11EdgeS002G005082F04AtanP2 = N3.frac (1269693653260227093871727578450564066801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_138741d3a8a1855a
  have hBridge3 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge10 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1269693653260227093871727578450564066801 : Int) * (35632760954776253401 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (45242690432418238808256753161588505889299865155376667440201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F04AtanP2 * (q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (45242690432418238808256753161588505889299865155376667440201) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45242690432418238808256753161588505889299865155376667440201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (45242690432418238808256753161588505889299865155376667440201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F04AtanP2 * (q11EdgeS002G005082F04AtanDown ^ 2)) = q11EdgeS002G005082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04AtanDown ^ 2) 2 q11EdgeS002G005082F04AtanP2 q11EdgeS002G005082F04AtanP3 q11EdgeS002G005082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb7bbd556f23adc9 : q11EdgeS002G005082F04AtanP4 = N3.frac (1612121973129301787922853545392406456790343861765048408561539854248255990373601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanP4_exact : (q11EdgeS002G005082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G005082F04AtanP4 = N3.frac (1612121973129301787922853545392406456790343861765048408561539854248255990373601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cb7bbd556f23adc9
  have hBridge2 : q11EdgeS002G005082F04AtanP3 = N3.frac (45242690432418238808256753161588505889299865155376667440201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8d825215cfa13121
  have hBridge3 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge10 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45242690432418238808256753161588505889299865155376667440201 : Int) * (35632760954776253401 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1612121973129301787922853545392406456790343861765048408561539854248255990373601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F04AtanP3 * (q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (1612121973129301787922853545392406456790343861765048408561539854248255990373601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1612121973129301787922853545392406456790343861765048408561539854248255990373601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1612121973129301787922853545392406456790343861765048408561539854248255990373601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F04AtanP3 * (q11EdgeS002G005082F04AtanDown ^ 2)) = q11EdgeS002G005082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04AtanDown ^ 2) 3 q11EdgeS002G005082F04AtanP3 q11EdgeS002G005082F04AtanP4 q11EdgeS002G005082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_374a7d5a1841744d : q11EdgeS002G005082F04AtanP5 = N3.frac (57444356898458637106448295702149503191852216313393054421166069314647639906038302596021485036867001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanP5_exact : (q11EdgeS002G005082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G005082F04AtanP5 = N3.frac (57444356898458637106448295702149503191852216313393054421166069314647639906038302596021485036867001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_374a7d5a1841744d
  have hBridge2 : q11EdgeS002G005082F04AtanP4 = N3.frac (1612121973129301787922853545392406456790343861765048408561539854248255990373601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cb7bbd556f23adc9
  have hBridge3 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge10 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1612121973129301787922853545392406456790343861765048408561539854248255990373601 : Int) * (35632760954776253401 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (57444356898458637106448295702149503191852216313393054421166069314647639906038302596021485036867001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F04AtanP4 * (q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (57444356898458637106448295702149503191852216313393054421166069314647639906038302596021485036867001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57444356898458637106448295702149503191852216313393054421166069314647639906038302596021485036867001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (57444356898458637106448295702149503191852216313393054421166069314647639906038302596021485036867001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F04AtanP4 * (q11EdgeS002G005082F04AtanDown ^ 2)) = q11EdgeS002G005082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04AtanDown ^ 2) 4 q11EdgeS002G005082F04AtanP4 q11EdgeS002G005082F04AtanP5 q11EdgeS002G005082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b97afe535018ab6b : q11EdgeS002G005082F04AtanP6 = N3.frac (2046901037563628844481392701427104119774577259253369495235982426168842211203430827165636760593198530552817573910920401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanP6_exact : (q11EdgeS002G005082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G005082F04AtanP6 = N3.frac (2046901037563628844481392701427104119774577259253369495235982426168842211203430827165636760593198530552817573910920401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b97afe535018ab6b
  have hBridge2 : q11EdgeS002G005082F04AtanP5 = N3.frac (57444356898458637106448295702149503191852216313393054421166069314647639906038302596021485036867001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_374a7d5a1841744d
  have hBridge3 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5969318299 : Int) * (5969318299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35632760954776253401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F04AtanDown ^ 2) = (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanDown) := pow_two q11EdgeS002G005082F04AtanDown
  have hBridge10 : (q11EdgeS002G005082F04AtanDown ^ 2) = N3.frac (35632760954776253401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57444356898458637106448295702149503191852216313393054421166069314647639906038302596021485036867001 : Int) * (35632760954776253401 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2046901037563628844481392701427104119774577259253369495235982426168842211203430827165636760593198530552817573910920401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F04AtanP5 * (q11EdgeS002G005082F04AtanDown ^ 2)) = N3.frac (2046901037563628844481392701427104119774577259253369495235982426168842211203430827165636760593198530552817573910920401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2046901037563628844481392701427104119774577259253369495235982426168842211203430827165636760593198530552817573910920401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2046901037563628844481392701427104119774577259253369495235982426168842211203430827165636760593198530552817573910920401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F04AtanP5 * (q11EdgeS002G005082F04AtanDown ^ 2)) = q11EdgeS002G005082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F04AtanDown ^ 2) 5 q11EdgeS002G005082F04AtanP5 q11EdgeS002G005082F04AtanP6 q11EdgeS002G005082F04AtanP5_exact hBridge19
def q11EdgeS002G005082F04AtanSeries : QI := ⟨((7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163 : Rat) / (6435 * 2 ^ 494)), ((7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS002G005082F04AtanShifted : QI := ⟨((7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163 : Rat) / (6435 * 2 ^ 494)), ((7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS002G005082F04AtanPositive : QI := ⟨((9724590354101850840520862403295356742206546987819044319915183694365795318854559478626904070152460852990824157087285730546497592838933612901886856404198494018607871759 : Rat) / (122737884521484375 * 2 ^ 494)), ((9724590354107560321986614912240382060627926704387242022666381693531011273162215020639822560184786030976536191523759696403355133287036447844373974502569243528386742513 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS002G005082F04AtanValue : QI := ⟨((106452206587 : Rat) / 68719476736), ((851617652697 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5a00b70c3bb4fa27 : q11EdgeS002G005082F04AtanSeries.lo = N3.frac (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d516eb8e00400016 : q11EdgeS002G005082F04AtanSeries.hi = N3.frac (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanSeries_exact : atser q11EdgeS002G005082F04AtanRatio = q11EdgeS002G005082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082F04AtanRatio q11EdgeS002G005082F04AtanDown q11EdgeS002G005082F04AtanUp q11EdgeS002G005082F04AtanH0 q11EdgeS002G005082F04AtanP6 q11EdgeS002G005082F04AtanSeries
    q11EdgeS002G005082F04AtanDown_exact q11EdgeS002G005082F04AtanUp_exact q11EdgeS002G005082F04AtanH0_exact q11EdgeS002G005082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F04AtanDown = N3.frac (5969318299) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G005082F04AtanUp = N3.frac (23877273197) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082F04AtanH0 = N3.frac (1218807995934156551609520986748767052216002240013231615024556671391604024566212813377442161876955425763997041754379899) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ef7bc5c2bbf83439
  have hBridge7 : q11EdgeS002G005082F04AtanP6 = N3.frac (2046901037563628844481392701427104119774577259253369495235982426168842211203430827165636760593198530552817573910920401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b97afe535018ab6b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5969318299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5969318299 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (5969318299 : Int) * (1218807995934156551609520986748767052216002240013231615024556671391604024566212813377442161876955425763997041754379899 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (7275452873097278302653451528823951680481270671935973481691409472900431698805139684022237490706230209420363596726286994498471801 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanH0) = N3.frac (7275452873097278302653451528823951680481270671935973481691409472900431698805139684022237490706230209420363596726286994498471801) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5969318299 : Int) * (2046901037563628844481392701427104119774577259253369495235982426168842211203430827165636760593198530552817573910920401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (12218603819770656038207002617633856036748671788650405605320543219772086274980262448180541818996062083368844529955242145621717899 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanP6) = N3.frac (12218603819770656038207002617633856036748671788650405605320543219772086274980262448180541818996062083368844529955242145621717899) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12218603819770656038207002617633856036748671788650405605320543219772086274980262448180541818996062083368844529955242145621717899 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (12218603819770656038207002617633856036748671788650405605320543219772086274980262448180541818996062083368844529955242145621717899 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanP6) / (13 : Rat)) = N3.frac (12218603819770656038207002617633856036748671788650405605320543219772086274980262448180541818996062083368844529955242145621717899) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((7275452873097278302653451528823951680481270671935973481691409472900431698805139684022237490706230209420363596726286994498471801 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (12218603819770656038207002617633856036748671788650405605320543219772086274980262448180541818996062083368844529955242145621717899 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanH0) - ((q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanP6) / (13 : Rat))) = N3.frac (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((7275452873097278302653451528823951680481270671935973481691409472900431698805139684022237490706230209420363596726286994498471801 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (12218603819770656038207002617633856036748671788650405605320543219772086274980262448180541818996062083368844529955242145621717899 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (7146329797487347864896813360300068187907061665728046169183350418116322940544607982562675704349058861216329769227933167939507329786419063749106347551173 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanH0) + ((q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanP6) / (13 : Rat))) = N3.frac (7146329797487347864896813360300068187907061665728046169183350418116322940544607982562675704349058861216329769227933167939507329786419063749106347551173) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23877273197 : Int) * 274877906944 - (5969318299 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G005082F04AtanUp - q11EdgeS002G005082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((7146329797487347864896813360300068187907061665728046169183350418116322940544607982562675704349058861216329769227933167939507329786419063749106347551173 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanH0) + ((q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G005082F04AtanUp - q11EdgeS002G005082F04AtanDown)) = N3.frac (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082F04AtanSeries.lo = N3.frac (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a00b70c3bb4fa27
  have hBridge52 : q11EdgeS002G005082F04AtanSeries.hi = N3.frac (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d516eb8e00400016
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanH0) - ((q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanP6) / (13 : Rat))) = q11EdgeS002G005082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanH0) + ((q11EdgeS002G005082F04AtanDown * q11EdgeS002G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G005082F04AtanUp - q11EdgeS002G005082F04AtanDown)) = q11EdgeS002G005082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_75b6fea37ca31cfd : q11EdgeS002G005082F04AtanShifted.lo = N3.frac (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2aa93dabcbc77a0c : q11EdgeS002G005082F04AtanShifted.hi = N3.frac (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanShifted_exact : atanS q11EdgeS002G005082F04AtanReduced = q11EdgeS002G005082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082F04AtanReduced q11EdgeS002G005082F04AtanRatio q11EdgeS002G005082F04AtanIndex q11EdgeS002G005082F04AtanSeries q11EdgeS002G005082F04AtanShifted
    q11EdgeS002G005082F04AtanIndex_exact q11EdgeS002G005082F04AtanRatio_exact q11EdgeS002G005082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F04AtanSeries.lo = N3.frac (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a00b70c3bb4fa27
  have hBridge5 : q11EdgeS002G005082F04AtanSeries.hi = N3.frac (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d516eb8e00400016
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082F04AtanSeries.lo) = N3.frac (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082F04AtanSeries.hi) = N3.frac (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082F04AtanShifted.lo = N3.frac (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75b6fea37ca31cfd
  have hBridge17 : q11EdgeS002G005082F04AtanShifted.hi = N3.frac (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2aa93dabcbc77a0c
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082F04AtanSeries.lo) = q11EdgeS002G005082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082F04AtanSeries.hi) = q11EdgeS002G005082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d956d07be6558cbd : q11EdgeS002G005082F04AtanPositive.lo = N3.frac (9724590354101850840520862403295356742206546987819044319915183694365795318854559478626904070152460852990824157087285730546497592838933612901886856404198494018607871759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6446b8982065783e : q11EdgeS002G005082F04AtanPositive.hi = N3.frac (9724590354107560321986614912240382060627926704387242022666381693531011273162215020639822560184786030976536191523759696403355133287036447844373974502569243528386742513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F04AtanPositive_exact : atanP q11EdgeS002G005082F04AtanMagnitude = q11EdgeS002G005082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082F04AtanMagnitude q11EdgeS002G005082F04AtanReduced q11EdgeS002G005082F04AtanShifted q11EdgeS002G005082F04AtanPositive
    q11EdgeS002G005082F04AtanReduced_exact q11EdgeS002G005082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F04AtanMagnitude = N3.frac (1385031955854713473589) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (1 : Int) * 30077705010000000000 < (1385031955854713473589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1354954250844713473588 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082F04AtanShifted.lo = N3.frac (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75b6fea37ca31cfd
  have hBridge24 : q11EdgeS002G005082F04AtanShifted.hi = N3.frac (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2aa93dabcbc77a0c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (7146329797786689125110716102103901704947657453156249827168815488062651864175162466979297505091717383542286156068477604837831992506565954083835007478213 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9724590354101850840520862403295356742206546987819044319915183694365795318854559478626904070152460852990824157087285730546497592838933612901886856404198494018607871759 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082F04AtanShifted.hi) = N3.frac (9724590354101850840520862403295356742206546987819044319915183694365795318854559478626904070152460852990824157087285730546497592838933612901886856404198494018607871759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (7146329797487347864884716942518495238429236733136588651706969233045559038995340644775101338936828401392631032827127066476972173701763374024940846831163 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9724590354107560321986614912240382060627926704387242022666381693531011273162215020639822560184786030976536191523759696403355133287036447844373974502569243528386742513 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082F04AtanShifted.lo) = N3.frac (9724590354107560321986614912240382060627926704387242022666381693531011273162215020639822560184786030976536191523759696403355133287036447844373974502569243528386742513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082F04AtanPositive.lo = N3.frac (9724590354101850840520862403295356742206546987819044319915183694365795318854559478626904070152460852990824157087285730546497592838933612901886856404198494018607871759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d956d07be6558cbd
  have hBridge46 : q11EdgeS002G005082F04AtanPositive.hi = N3.frac (9724590354107560321986614912240382060627926704387242022666381693531011273162215020639822560184786030976536191523759696403355133287036447844373974502569243528386742513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6446b8982065783e
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9724590354101850840520862403295356742206546987819044319915183694365795318854559478626904070152460852990824157087285730546497592838933612901886856404198494018607871759 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9724590354101850840520862403295356742206546987819044319915183694365795318854559478626904070152460852990824157087285730546497592838933612901886856404198494018607871759 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082F04AtanShifted.hi) = q11EdgeS002G005082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9724590354107560321986614912240382060627926704387242022666381693531011273162215020639822560184786030976536191523759696403355133287036447844373974502569243528386742513 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9724590354107560321986614912240382060627926704387242022666381693531011273162215020639822560184786030976536191523759696403355133287036447844373974502569243528386742513 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082F04AtanShifted.lo) = q11EdgeS002G005082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082F04AtanValue_exact : atanI q11EdgeS002G005082F04AtanArgument = q11EdgeS002G005082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082F04AtanArgument q11EdgeS002G005082F04AtanMagnitude q11EdgeS002G005082F04AtanPositive q11EdgeS002G005082F04AtanValue
    q11EdgeS002G005082F04AtanMagnitude_exact q11EdgeS002G005082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F04AtanArgument = N3.frac (1385031955854713473589) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (0 : Int) * 30077705010000000000 ≤ (1385031955854713473589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1385031955854713473589 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082F04AtanPositive.lo = N3.frac (9724590354101850840520862403295356742206546987819044319915183694365795318854559478626904070152460852990824157087285730546497592838933612901886856404198494018607871759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d956d07be6558cbd
  have hBridge10 : q11EdgeS002G005082F04AtanPositive.hi = N3.frac (9724590354107560321986614912240382060627926704387242022666381693531011273162215020639822560184786030976536191523759696403355133287036447844373974502569243528386742513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6446b8982065783e
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1703235305392 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9724590354101850840520862403295356742206546987819044319915183694365795318854559478626904070152460852990824157087285730546497592838933612901886856404198494018607871759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5921133917617476954792866692851334530927017229759232574652090218383728844939302008522022279346443078246459210180629470918589228222959393329895245407340711185150377984 rfl
  have hInt13 : (9724590354101850840520862403295356742206546987819044319915183694365795318854559478626904070152460852990824157087285730546497592838933612901886856404198494018607871759 : Int) * 1099511627776 < ((1703235305392 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 356507307783588673001063986435860837039304347756107849028745730112917136093570418188655774782797807507755259121324159810225685369609392903222655392659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS002G005082F04AtanPositive.lo) = N3.frac (1703235305392) 1099511627776 := root129_rdn_cert (1703235305392 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1703235305394 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9724590354107560321986614912240382060627926704387242022666381693531011273162215020639822560184786030976536191523759696403355133287036447844373974502569243528386742513 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5921133952382854833899724368588070006649268318797397747192137349262666960837994177661231530436362046132301805998356750423082813284653169347549831649460923726810841087 rfl
  have hInt17 : (9724590354107560321986614912240382060627926704387242022666381693531011273162215020639822560184786030976536191523759696403355133287036447844373974502569243528386742513 : Int) * 1099511627776 ≤ (1703235305394 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 356507273018210793894206310699125361317053258717942676488698599233979020194878249049446523692878839621912663303596880305732100307915616885568069150539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS002G005082F04AtanPositive.hi) = N3.frac (1703235305394) 1099511627776 := root129_rup_cert (1703235305394 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082F04AtanValue.lo = N3.frac (106452206587) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G005082F04AtanValue.hi = N3.frac (851617652697) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703235305392 : Int) * 68719476736 = (106452206587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082F04AtanPositive.lo) = q11EdgeS002G005082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703235305394 : Int) * 549755813888 = (851617652697 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082F04AtanPositive.hi) = q11EdgeS002G005082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082F04 : EV := ⟨⟨((7314220562441 : Rat) / 1099511627776), ((7314220562687 : Rat) / 1099511627776)⟩, ⟨((4246519183237 : Rat) / 2199023255552), ((1061629795827 : Rat) / 549755813888)⟩, ⟨((106452206587 : Rat) / 68719476736), ((851617652697 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G005082F04AtU_exact : edge q11EdgeS002G005082F04U q11EdgeS002G005082Y = q11EdgeS002G005082F04 := by
  refine q11Edge082_exact q11EdgeS002G005082F04U q11EdgeS002G005082Y q11EdgeS002G005082F04LogArgument q11EdgeS002G005082F04AtanArgument q11EdgeS002G005082F04LogValue q11EdgeS002G005082F04AtanValue q11EdgeS002G005082F04
    q11EdgeS002G005082F04LogArgument_exact q11EdgeS002G005082F04AtanArgument_exact q11EdgeS002G005082F04LogValue_exact q11EdgeS002G005082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F04U = N3.frac (1385031955854713473589) (200862558245140805000) := rfl
  have hBridge5 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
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
  have hInt17 : 0 < (200862558245140805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200862558245140804999 rfl
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (1385031955854713473589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1385031955854713473589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082F04LogValue.lo = N3.frac (4246519183237) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G005082F04LogValue.hi = N3.frac (1061629795827) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4246519183237 : Int) * (2199023255552 : Int) = (4246519183237 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.lo) = N3.frac (4246519183237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1061629795827 : Int) * (549755813888 : Int) = (1061629795827 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.hi) = N3.frac (1061629795827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082F04AtanValue.lo = N3.frac (106452206587) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G005082F04AtanValue.hi = N3.frac (851617652697) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4246519183237 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047495927685 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.lo) - (1 : Rat)) = N3.frac (2047495927685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6795406719242042355319046144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1385031955854713473589 : Int) * (2047495927685 : Int) * (6795406719242042355319046144000 : Int) = (43628419835786408164399666175561 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.lo) - (1 : Rat))) = N3.frac (43628419835786408164399666175561) (6795406719242042355319046144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21567452966344372709752832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (106452206587 : Int) * (21567452966344372709752832 : Int) = (5002871980292757657609375 : Int) * 40172511649028161 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082F04AtanValue.lo) = N3.frac (5002871980292757657609375) (21567452966344372709752832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6795406719242042355319046144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21567452966344372709752832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88340287350146550619147599872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((43628419835786408164399666175561 : Int) * 21567452966344372709752832 + (5002871980292757657609375 : Int) * 6795406719242042355319046144000) * (88340287350146550619147599872000 : Int) = (587661221496502441502763660282293 : Int) * 6795406719242042355319046144000 * 21567452966344372709752832 := rfl
  have hBridge57 : ((q11EdgeS002G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F04AtanValue.lo)) = N3.frac (587661221496502441502763660282293) (88340287350146550619147599872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1061629795827 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (511873981939 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.hi) - (1 : Rat)) = N3.frac (511873981939) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110425359187683188273934499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1385031955854713473589 : Int) * (511873981939 : Int) * (110425359187683188273934499840000 : Int) = (708961822356113449887915739509071 : Int) * 200862558245140805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.hi) - (1 : Rat))) = N3.frac (708961822356113449887915739509071) (110425359187683188273934499840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (851617652697 : Int) * (172539623730754981678022656 : Int) = (40022975842389057674953125 : Int) * 40172511649028161 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082F04AtanValue.hi) = N3.frac (40022975842389057674953125) (172539623730754981678022656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110425359187683188273934499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110425359187683188273934499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((708961822356113449887915739509071 : Int) * 172539623730754981678022656 + (40022975842389057674953125 : Int) * 110425359187683188273934499840000) * (110425359187683188273934499840000 : Int) = (734576526895242446799885739509071 : Int) * 110425359187683188273934499840000 * 172539623730754981678022656 := rfl
  have hBridge77 : ((q11EdgeS002G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F04AtanValue.hi)) = N3.frac (734576526895242446799885739509071) (110425359187683188273934499840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88340287350146550619147599872000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7314220562441 : Int) * 88340287350146550619147599872000 ≤ (587661221496502441502763660282293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63421174104056999828796492218368 rfl
  have hInt80 : (587661221496502441502763660282293 : Int) * 1099511627776 < ((7314220562441 : Int)+1) * 88340287350146550619147599872000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24919113246089550790351107653631 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F04AtanValue.lo))) = N3.frac (7314220562441) 1099511627776 := root129_rdn_cert (7314220562441 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110425359187683188273934499840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7314220562687 : Int)-1) * 110425359187683188273934499840000 < (734576526895242446799885739509071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88876893431777051595393357316095 rfl
  have hInt84 : (734576526895242446799885739509071 : Int) * 1099511627776 ≤ (7314220562687 : Int) * 110425359187683188273934499840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21548465755906136678541142523904 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F04AtanValue.hi))) = N3.frac (7314220562687) 1099511627776 := root129_rup_cert (7314220562687 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082F04.g.lo = N3.frac (7314220562441) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7314220562441 : Int) * 1099511627776 = (7314220562441 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F04AtanValue.lo))) = q11EdgeS002G005082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082F04.g.hi = N3.frac (7314220562687) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7314220562687 : Int) * 1099511627776 = (7314220562687 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F04AtanValue.hi))) = q11EdgeS002G005082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082F04.l.lo = N3.frac (4246519183237) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4246519183237 : Int) * 2199023255552 = (4246519183237 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.lo) = q11EdgeS002G005082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082F04.l.hi = N3.frac (1061629795827) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1061629795827 : Int) * 549755813888 = (1061629795827 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F04LogValue.hi) = q11EdgeS002G005082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082F04.a.lo = N3.frac (106452206587) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106452206587 : Int) * 68719476736 = (106452206587 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G005082F04AtanValue.lo = q11EdgeS002G005082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082F04.a.hi = N3.frac (851617652697) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851617652697 : Int) * 549755813888 = (851617652697 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G005082F04AtanValue.hi = q11EdgeS002G005082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082F04_exact : edge (q11EdgeS002G005082X + frequencyEdge 4) q11EdgeS002G005082Y = q11EdgeS002G005082F04 := by
  rw [q11EdgeS002G005082F04U_exact]
  exact q11EdgeS002G005082F04AtU_exact

end Li2Lean.P0.Q11Data
end
