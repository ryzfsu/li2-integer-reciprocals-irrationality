/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G037.Coordinates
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
def q11EdgeS004G037082F00U : Rat := ((15214503208073034844221 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082F00LogArgument : Rat := ((282640557174579620788120203610406385737096841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082F00AtanArgument : Rat := ((5071501069357678281407 : Rat) / 2384194466950000000000)
theorem q11EdgeS004G037082F00U_exact : q11EdgeS004G037082X + frequencyEdge 0 = q11EdgeS004G037082F00U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 2 + (1 : Int) * 6951124093976657645000) * (6951124093976657645000 : Int) = (15214503208073034844221 : Int) * 6951124093976657645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G037082X + frequencyEdge 0) = N3.frac (15214503208073034844221) (6951124093976657645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082F00U = N3.frac (15214503208073034844221) (6951124093976657645000) := rfl
  have hInt9 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15214503208073034844221 : Int) * 6951124093976657645000 = (15214503208073034844221 : Int) * 6951124093976657645000 := rfl
  have hBridge12 : (q11EdgeS004G037082X + frequencyEdge 0) = q11EdgeS004G037082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082F00LogArgument_exact : q11EdgeS004G037082F00U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082F00LogArgument := by
  have hBridge1 : q11EdgeS004G037082F00U = N3.frac (15214503208073034844221) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15214503208073034844221 : Int) * (15214503208073034844221 : Int) * (48318126169862809623498142125536946025000000 : Int) = (231481107868464669007397703610406385737096841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082F00U * q11EdgeS004G037082F00U) = N3.frac (231481107868464669007397703610406385737096841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00U ^ 2) = (q11EdgeS004G037082F00U * q11EdgeS004G037082F00U) := pow_two q11EdgeS004G037082F00U
  have hBridge8 : (q11EdgeS004G037082F00U ^ 2) = N3.frac (231481107868464669007397703610406385737096841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt10 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1430516680170000000 : Int) * (1430516680170000000 : Int) * (1932725046794512384939925685021477841 : Int) = (2046377972244598071228900000000000000 : Int) * 1390224818795331529 * 1390224818795331529 := rfl
  have hBridge14 : (q11EdgeS004G037082Y * q11EdgeS004G037082Y) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G037082Y ^ 2) = (q11EdgeS004G037082Y * q11EdgeS004G037082Y) := pow_two q11EdgeS004G037082Y
  have hBridge16 : (q11EdgeS004G037082Y ^ 2) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := hBridge15.trans hBridge14
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((231481107868464669007397703610406385737096841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (282640557174579620788120203610406385737096841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082F00U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (282640557174579620788120203610406385737096841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082F00LogArgument = N3.frac (282640557174579620788120203610406385737096841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282640557174579620788120203610406385737096841 : Int) * 48318126169862809623498142125536946025000000 = (282640557174579620788120203610406385737096841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082F00U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082F00AtanArgument_exact : q11EdgeS004G037082F00U / q11EdgeS004G037082Y = q11EdgeS004G037082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G037082F00U = N3.frac (15214503208073034844221) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15214503208073034844221 : Int) * 1390224818795331529 * (2384194466950000000000 : Int) = (5071501069357678281407 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082F00U / q11EdgeS004G037082Y) = N3.frac (5071501069357678281407) (2384194466950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082F00AtanArgument = N3.frac (5071501069357678281407) (2384194466950000000000) := rfl
  have hInt10 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5071501069357678281407 : Int) * 2384194466950000000000 = (5071501069357678281407 : Int) * 2384194466950000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082F00U / q11EdgeS004G037082Y) = q11EdgeS004G037082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082F00LogK : Int := 3
def q11EdgeS004G037082F00LogDown : Rat := ((401979810333 : Rat) / 549755813888)
def q11EdgeS004G037082F00LogUp : Rat := ((803959620667 : Rat) / 1099511627776)
def q11EdgeS004G037082F00LogY : Rat := ((-147776003555 : Rat) / 951735624221)
theorem q11EdgeS004G037082F00LogK_exact : logRed q11EdgeS004G037082F00LogArgument = q11EdgeS004G037082F00LogK := by
  have hBridge1 : q11EdgeS004G037082F00LogArgument = N3.frac (282640557174579620788120203610406385737096841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17449266722230196032824687071240311633655239 : Int) * 282640557174579620788120203610406385737096841 + (102070813990612094751597769392173718951752518 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082F00LogArgument.num = (282640557174579620788120203610406385737096841 : Int) ∧ q11EdgeS004G037082F00LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (-17449266722230196032824687071240311633655239) (102070813990612094751597769392173718951752518) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 282640557174579620788120203610406385737096841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (282640557174579620788120203610406385737096841 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 282640557174579620788120203610406385737096841 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 48318126169862809623498142125536946025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (48318126169862809623498142125536946025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 48318126169862809623498142125536946025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (193272504679451238493992568502147784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282640557174579620788120203610406385737096841 : Int) * 1 * (193272504679451238493992568502147784100000000 : Int) = (282640557174579620788120203610406385737096841 : Int) * 48318126169862809623498142125536946025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082F00LogArgument / pow2z (2 : Int)) = N3.frac (282640557174579620788120203610406385737096841) (193272504679451238493992568502147784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (193272504679451238493992568502147784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193272504679451238493992568502147784099999999 rfl
  have hInt41 : (4 : Int) * 193272504679451238493992568502147784100000000 < (282640557174579620788120203610406385737096841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74831652805933908388390336822628020811290522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G037082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (147 : Int) - 145 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G037082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 282640557174579620788120203610406385737096841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G037082F00LogArgument (2) he hBridge42
theorem q11EdgeS004G037082F00LogDown_exact : rdn (q11EdgeS004G037082F00LogArgument / pow2z q11EdgeS004G037082F00LogK) = q11EdgeS004G037082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G037082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G037082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F00LogArgument = N3.frac (282640557174579620788120203610406385737096841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (386545009358902476987985137004295568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282640557174579620788120203610406385737096841 : Int) * 1 * (386545009358902476987985137004295568200000000 : Int) = (282640557174579620788120203610406385737096841 : Int) * 48318126169862809623498142125536946025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F00LogArgument / pow2z q11EdgeS004G037082F00LogK) = N3.frac (282640557174579620788120203610406385737096841) (386545009358902476987985137004295568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (386545009358902476987985137004295568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (803959620666 : Int) * 386545009358902476987985137004295568200000000 ≤ (282640557174579620788120203610406385737096841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18979011914528089210972692043364815257455616 rfl
  have hInt18 : (282640557174579620788120203610406385737096841 : Int) * 1099511627776 < ((803959620666 : Int)+1) * 386545009358902476987985137004295568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367565997444374387777012444960930752942544383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082F00LogArgument / pow2z q11EdgeS004G037082F00LogK)) = N3.frac (803959620666) 1099511627776 := root129_rdn_cert (803959620666 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082F00LogDown = N3.frac (401979810333) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (803959620666 : Int) * 549755813888 = (401979810333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082F00LogArgument / pow2z q11EdgeS004G037082F00LogK)) = q11EdgeS004G037082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082F00LogUp_exact : rup (q11EdgeS004G037082F00LogArgument / pow2z q11EdgeS004G037082F00LogK) = q11EdgeS004G037082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G037082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G037082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F00LogArgument = N3.frac (282640557174579620788120203610406385737096841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (386545009358902476987985137004295568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282640557174579620788120203610406385737096841 : Int) * 1 * (386545009358902476987985137004295568200000000 : Int) = (282640557174579620788120203610406385737096841 : Int) * 48318126169862809623498142125536946025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F00LogArgument / pow2z q11EdgeS004G037082F00LogK) = N3.frac (282640557174579620788120203610406385737096841) (386545009358902476987985137004295568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (386545009358902476987985137004295568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((803959620667 : Int)-1) * 386545009358902476987985137004295568200000000 < (282640557174579620788120203610406385737096841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18979011914528089210972692043364815257455615 rfl
  have hInt18 : (282640557174579620788120203610406385737096841 : Int) * 1099511627776 ≤ (803959620667 : Int) * 386545009358902476987985137004295568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367565997444374387777012444960930752942544384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082F00LogArgument / pow2z q11EdgeS004G037082F00LogK)) = N3.frac (803959620667) 1099511627776 := root129_rup_cert (803959620667 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082F00LogUp = N3.frac (803959620667) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (803959620667 : Int) * 1099511627776 = (803959620667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082F00LogArgument / pow2z q11EdgeS004G037082F00LogK)) = q11EdgeS004G037082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082F00LogY_exact : logCoordinate q11EdgeS004G037082F00LogDown = q11EdgeS004G037082F00LogY := by
  have hBridge1 : q11EdgeS004G037082F00LogDown = N3.frac (401979810333) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((401979810333 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-147776003555 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082F00LogDown - (1 : Rat)) = N3.frac (-147776003555) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((401979810333 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (951735624221 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082F00LogDown + (1 : Rat)) = N3.frac (951735624221) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-147776003555 : Int) * 549755813888 * (951735624221 : Int) = (-147776003555 : Int) * 549755813888 * (951735624221 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082F00LogDown - (1 : Rat)) / (q11EdgeS004G037082F00LogDown + (1 : Rat))) = N3.frac (-147776003555) (951735624221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082F00LogDown = ((q11EdgeS004G037082F00LogDown - (1 : Rat)) / (q11EdgeS004G037082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082F00LogDown = N3.frac (-147776003555) (951735624221) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt23 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-147776003555 : Int) * 951735624221 = (-147776003555 : Int) * 951735624221 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082F00LogDown = q11EdgeS004G037082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082F00LogH0 : Rat := ((426013737010504076167242493317946625485977115786759609069570969007464442142250441291800424560232425070126069998723028143068 : Rat) / 422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293)
def q11EdgeS004G037082F00LogH1 : Rat := ((157793254060782092626643773991473128028013515954788615466336767180963909253384654059883260942747431 : Rat) / 466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973)
def q11EdgeS004G037082F00LogH2 : Rat := ((524067074406584431658618270220209430032684251662230741187943350787346655328 : Rat) / 2575142061714683894004473284431883412803985721301078679308825899831189527265)
def q11EdgeS004G037082F00LogH3 : Rat := ((82780169307956149716052066803752137657895282553119 : Rat) / 568589109333028259823848933560580367564147460001733)
def q11EdgeS004G037082F00LogH4 : Rat := ((10160347407564888094167476 : Rat) / 89674269142722315663827259)
def q11EdgeS004G037082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082F00LogP1 : Rat := ((21837747226687372638025 : Rat) / 905800698411336521856841)
def q11EdgeS004G037082F00LogP2 : Rat := ((476887203936692034914989972880805447675900625 : Rat) / 820474905242465021390835401963319433714498499281)
def q11EdgeS004G037082F00LogP3 : Rat := ((10414142215211191980491447595227146457905589470101191167823996265625 : Rat) / 743186742197599969409660399547441100376330655498146804995332150023431321)
def q11EdgeS004G037082F00LogP4 : Rat := ((227421405278556099083367790153531119070505838280460697014900292542608713718250404875390625 : Rat) / 673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961)
def q11EdgeS004G037082F00LogP5 : Rat := ((4966371162411133461332869867952912111905761873410359180269169643258404181621508110904804284146877825308603515625 : Rat) / 609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201)
def q11EdgeS004G037082F00LogP6 : Rat := ((108454358078643872864055483748454416864170679529325271897710238003494021185654666369920757358472966596634230114623441314513945556640625 : Rat) / 552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041)
theorem q11EdgeS004G037082F00LogH6_exact : hsum (q11EdgeS004G037082F00LogY ^ 2) 6 0 = q11EdgeS004G037082F00LogH6 := by
  have hBridge1 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt2 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge6 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge8 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082F00LogH5_exact : hsum (q11EdgeS004G037082F00LogY ^ 2) 5 1 = q11EdgeS004G037082F00LogH5 := by
  have hBridge1 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt2 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge6 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge8 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21837747226687372638025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 905800698411336521856841 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH6)) = q11EdgeS004G037082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 5 0 q11EdgeS004G037082F00LogH6 q11EdgeS004G037082F00LogH5 q11EdgeS004G037082F00LogH6_exact hBridge32
theorem q11EdgeS004G037082F00LogH4_exact : hsum (q11EdgeS004G037082F00LogY ^ 2) 4 2 = q11EdgeS004G037082F00LogH4 := by
  have hBridge1 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt2 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge6 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge8 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F00LogH4 = N3.frac (10160347407564888094167476) (89674269142722315663827259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9963807682524701740425251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21837747226687372638025 : Int) * (1 : Int) * (9963807682524701740425251 : Int) = (21837747226687372638025 : Int) * 905800698411336521856841 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH5) = N3.frac (21837747226687372638025) (9963807682524701740425251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9963807682524701740425251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89674269142722315663827259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9963807682524701740425251 + (21837747226687372638025 : Int) * 9) * (89674269142722315663827259 : Int) = (10160347407564888094167476 : Int) * 9 * 9963807682524701740425251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH5)) = N3.frac (10160347407564888094167476) (89674269142722315663827259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89674269142722315663827259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89674269142722315663827259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10160347407564888094167476 : Int) * 89674269142722315663827259 = (10160347407564888094167476 : Int) * 89674269142722315663827259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH5)) = q11EdgeS004G037082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 4 1 q11EdgeS004G037082F00LogH5 q11EdgeS004G037082F00LogH4 q11EdgeS004G037082F00LogH5_exact hBridge32
theorem q11EdgeS004G037082F00LogH3_exact : hsum (q11EdgeS004G037082F00LogY ^ 2) 3 3 = q11EdgeS004G037082F00LogH3 := by
  have hBridge1 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt2 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge6 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge8 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F00LogH3 = N3.frac (82780169307956149716052066803752137657895282553119) (568589109333028259823848933560580367564147460001733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F00LogH4 = N3.frac (10160347407564888094167476) (89674269142722315663827259) := rfl
  have hInt19 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89674269142722315663827259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81227015619004037117692704794368623937735351428819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21837747226687372638025 : Int) * (10160347407564888094167476 : Int) * (81227015619004037117692704794368623937735351428819 : Int) = (221879098421730371194194572769073388594275874900 : Int) * 905800698411336521856841 * 89674269142722315663827259 := rfl
  have hBridge23 : ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH4) = N3.frac (221879098421730371194194572769073388594275874900) (81227015619004037117692704794368623937735351428819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81227015619004037117692704794368623937735351428819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (568589109333028259823848933560580367564147460001733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81227015619004037117692704794368623937735351428819 + (221879098421730371194194572769073388594275874900 : Int) * 7) * (568589109333028259823848933560580367564147460001733 : Int) = (82780169307956149716052066803752137657895282553119 : Int) * 7 * 81227015619004037117692704794368623937735351428819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH4)) = N3.frac (82780169307956149716052066803752137657895282553119) (568589109333028259823848933560580367564147460001733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (568589109333028259823848933560580367564147460001733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (568589109333028259823848933560580367564147460001733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82780169307956149716052066803752137657895282553119 : Int) * 568589109333028259823848933560580367564147460001733 = (82780169307956149716052066803752137657895282553119 : Int) * 568589109333028259823848933560580367564147460001733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH4)) = q11EdgeS004G037082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 3 2 q11EdgeS004G037082F00LogH4 q11EdgeS004G037082F00LogH3 q11EdgeS004G037082F00LogH4_exact hBridge32
theorem q11EdgeS004G037082F00LogH2_exact : hsum (q11EdgeS004G037082F00LogY ^ 2) 2 4 = q11EdgeS004G037082F00LogH2 := by
  have hBridge1 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt2 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge6 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge8 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F00LogH2 = N3.frac (524067074406584431658618270220209430032684251662230741187943350787346655328) (2575142061714683894004473284431883412803985721301078679308825899831189527265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F00LogH3 = N3.frac (82780169307956149716052066803752137657895282553119) (568589109333028259823848933560580367564147460001733) := rfl
  have hInt19 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (568589109333028259823848933560580367564147460001733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (515028412342936778800894656886376682560797144260215735861765179966237905453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21837747226687372638025 : Int) * (82780169307956149716052066803752137657895282553119 : Int) * (515028412342936778800894656886376682560797144260215735861765179966237905453 : Int) = (1807732412729530571544722666766549494377421480403001065235634164221749975 : Int) * 905800698411336521856841 * 568589109333028259823848933560580367564147460001733 := rfl
  have hBridge23 : ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH3) = N3.frac (1807732412729530571544722666766549494377421480403001065235634164221749975) (515028412342936778800894656886376682560797144260215735861765179966237905453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (515028412342936778800894656886376682560797144260215735861765179966237905453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2575142061714683894004473284431883412803985721301078679308825899831189527265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 515028412342936778800894656886376682560797144260215735861765179966237905453 + (1807732412729530571544722666766549494377421480403001065235634164221749975 : Int) * 5) * (2575142061714683894004473284431883412803985721301078679308825899831189527265 : Int) = (524067074406584431658618270220209430032684251662230741187943350787346655328 : Int) * 5 * 515028412342936778800894656886376682560797144260215735861765179966237905453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH3)) = N3.frac (524067074406584431658618270220209430032684251662230741187943350787346655328) (2575142061714683894004473284431883412803985721301078679308825899831189527265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2575142061714683894004473284431883412803985721301078679308825899831189527265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2575142061714683894004473284431883412803985721301078679308825899831189527265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (524067074406584431658618270220209430032684251662230741187943350787346655328 : Int) * 2575142061714683894004473284431883412803985721301078679308825899831189527265 = (524067074406584431658618270220209430032684251662230741187943350787346655328 : Int) * 2575142061714683894004473284431883412803985721301078679308825899831189527265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH3)) = q11EdgeS004G037082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 2 3 q11EdgeS004G037082F00LogH3 q11EdgeS004G037082F00LogH2 q11EdgeS004G037082F00LogH3_exact hBridge32
theorem q11EdgeS004G037082F00LogH1_exact : hsum (q11EdgeS004G037082F00LogY ^ 2) 1 5 = q11EdgeS004G037082F00LogH1 := by
  have hBridge1 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt2 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge6 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge8 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F00LogH1 = N3.frac (157793254060782092626643773991473128028013515954788615466336767180963909253384654059883260942747431) (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F00LogH2 = N3.frac (524067074406584431658618270220209430032684251662230741187943350787346655328) (2575142061714683894004473284431883412803985721301078679308825899831189527265) := rfl
  have hInt19 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2575142061714683894004473284431883412803985721301078679308825899831189527265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21837747226687372638025 : Int) * (524067074406584431658618270220209430032684251662230741187943350787346655328 : Int) * (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 : Int) = (2288888860144110827204935122342675331292603851932062618677174877825626396328873310278193556329440 : Int) * 905800698411336521856841 * 2575142061714683894004473284431883412803985721301078679308825899831189527265 := rfl
  have hBridge23 : ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH2) = N3.frac (2288888860144110827204935122342675331292603851932062618677174877825626396328873310278193556329440) (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 + (2288888860144110827204935122342675331292603851932062618677174877825626396328873310278193556329440 : Int) * 3) * (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 : Int) = (157793254060782092626643773991473128028013515954788615466336767180963909253384654059883260942747431 : Int) * 3 * 466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH2)) = N3.frac (157793254060782092626643773991473128028013515954788615466336767180963909253384654059883260942747431) (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157793254060782092626643773991473128028013515954788615466336767180963909253384654059883260942747431 : Int) * 466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 = (157793254060782092626643773991473128028013515954788615466336767180963909253384654059883260942747431 : Int) * 466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH2)) = q11EdgeS004G037082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 1 4 q11EdgeS004G037082F00LogH2 q11EdgeS004G037082F00LogH1 q11EdgeS004G037082F00LogH2_exact hBridge32
theorem q11EdgeS004G037082F00LogH0_exact : hsum (q11EdgeS004G037082F00LogY ^ 2) 0 6 = q11EdgeS004G037082F00LogH0 := by
  have hBridge1 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt2 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge6 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge8 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082F00LogH0 = N3.frac (426013737010504076167242493317946625485977115786759609069570969007464442142250441291800424560232425070126069998723028143068) (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082F00LogH1 = N3.frac (157793254060782092626643773991473128028013515954788615466336767180963909253384654059883260942747431) (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973) := rfl
  have hInt19 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21837747226687372638025 : Int) * (157793254060782092626643773991473128028013515954788615466336767180963909253384654059883260942747431 : Int) * (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 : Int) = (3445849196255820143954273959875919281577755776200706045378574911132235668544445865173001037357510839536632156137761663775 : Int) * 905800698411336521856841 * 466513095601913945398316516607391358090162736308569658542978776909414848571167342248815202159253973 := rfl
  have hBridge23 : ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH1) = N3.frac (3445849196255820143954273959875919281577755776200706045378574911132235668544445865173001037357510839536632156137761663775) (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 + (3445849196255820143954273959875919281577755776200706045378574911132235668544445865173001037357510839536632156137761663775 : Int) * 1) * (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 : Int) = (426013737010504076167242493317946625485977115786759609069570969007464442142250441291800424560232425070126069998723028143068 : Int) * 1 * 422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH1)) = N3.frac (426013737010504076167242493317946625485977115786759609069570969007464442142250441291800424560232425070126069998723028143068) (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (426013737010504076167242493317946625485977115786759609069570969007464442142250441291800424560232425070126069998723028143068 : Int) * 422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 = (426013737010504076167242493317946625485977115786759609069570969007464442142250441291800424560232425070126069998723028143068 : Int) * 422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082F00LogY ^ 2) * q11EdgeS004G037082F00LogH1)) = q11EdgeS004G037082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 0 5 q11EdgeS004G037082F00LogH1 q11EdgeS004G037082F00LogH0 q11EdgeS004G037082F00LogH1_exact hBridge32
theorem q11EdgeS004G037082F00LogP0_exact : (q11EdgeS004G037082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082F00LogP0 := by
  have hBridge1 : q11EdgeS004G037082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082F00LogP1_exact : (q11EdgeS004G037082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082F00LogP1 := by
  have hBridge1 : q11EdgeS004G037082F00LogP1 = N3.frac (21837747226687372638025) (905800698411336521856841) := rfl
  have hBridge2 : q11EdgeS004G037082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt4 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge8 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge10 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21837747226687372638025 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 1 * 905800698411336521856841 := rfl
  have hBridge15 : (q11EdgeS004G037082F00LogP0 * (q11EdgeS004G037082F00LogY ^ 2)) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21837747226687372638025 : Int) * 905800698411336521856841 = (21837747226687372638025 : Int) * 905800698411336521856841 := rfl
  have hBridge19 : (q11EdgeS004G037082F00LogP0 * (q11EdgeS004G037082F00LogY ^ 2)) = q11EdgeS004G037082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 0 q11EdgeS004G037082F00LogP0 q11EdgeS004G037082F00LogP1 q11EdgeS004G037082F00LogP0_exact hBridge19
theorem q11EdgeS004G037082F00LogP2_exact : (q11EdgeS004G037082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082F00LogP2 := by
  have hBridge1 : q11EdgeS004G037082F00LogP2 = N3.frac (476887203936692034914989972880805447675900625) (820474905242465021390835401963319433714498499281) := rfl
  have hBridge2 : q11EdgeS004G037082F00LogP1 = N3.frac (21837747226687372638025) (905800698411336521856841) := rfl
  have hBridge3 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt4 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge8 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge10 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge9.trans hBridge8
  have hInt11 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (820474905242465021390835401963319433714498499281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21837747226687372638025 : Int) * (21837747226687372638025 : Int) * (820474905242465021390835401963319433714498499281 : Int) = (476887203936692034914989972880805447675900625 : Int) * 905800698411336521856841 * 905800698411336521856841 := rfl
  have hBridge15 : (q11EdgeS004G037082F00LogP1 * (q11EdgeS004G037082F00LogY ^ 2)) = N3.frac (476887203936692034914989972880805447675900625) (820474905242465021390835401963319433714498499281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (820474905242465021390835401963319433714498499281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (820474905242465021390835401963319433714498499281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (476887203936692034914989972880805447675900625 : Int) * 820474905242465021390835401963319433714498499281 = (476887203936692034914989972880805447675900625 : Int) * 820474905242465021390835401963319433714498499281 := rfl
  have hBridge19 : (q11EdgeS004G037082F00LogP1 * (q11EdgeS004G037082F00LogY ^ 2)) = q11EdgeS004G037082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 1 q11EdgeS004G037082F00LogP1 q11EdgeS004G037082F00LogP2 q11EdgeS004G037082F00LogP1_exact hBridge19
theorem q11EdgeS004G037082F00LogP3_exact : (q11EdgeS004G037082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082F00LogP3 := by
  have hBridge1 : q11EdgeS004G037082F00LogP3 = N3.frac (10414142215211191980491447595227146457905589470101191167823996265625) (743186742197599969409660399547441100376330655498146804995332150023431321) := rfl
  have hBridge2 : q11EdgeS004G037082F00LogP2 = N3.frac (476887203936692034914989972880805447675900625) (820474905242465021390835401963319433714498499281) := rfl
  have hBridge3 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt4 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge8 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge10 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge9.trans hBridge8
  have hInt11 : (820474905242465021390835401963319433714498499281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (743186742197599969409660399547441100376330655498146804995332150023431321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (476887203936692034914989972880805447675900625 : Int) * (21837747226687372638025 : Int) * (743186742197599969409660399547441100376330655498146804995332150023431321 : Int) = (10414142215211191980491447595227146457905589470101191167823996265625 : Int) * 820474905242465021390835401963319433714498499281 * 905800698411336521856841 := rfl
  have hBridge15 : (q11EdgeS004G037082F00LogP2 * (q11EdgeS004G037082F00LogY ^ 2)) = N3.frac (10414142215211191980491447595227146457905589470101191167823996265625) (743186742197599969409660399547441100376330655498146804995332150023431321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (743186742197599969409660399547441100376330655498146804995332150023431321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (743186742197599969409660399547441100376330655498146804995332150023431321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10414142215211191980491447595227146457905589470101191167823996265625 : Int) * 743186742197599969409660399547441100376330655498146804995332150023431321 = (10414142215211191980491447595227146457905589470101191167823996265625 : Int) * 743186742197599969409660399547441100376330655498146804995332150023431321 := rfl
  have hBridge19 : (q11EdgeS004G037082F00LogP2 * (q11EdgeS004G037082F00LogY ^ 2)) = q11EdgeS004G037082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 2 q11EdgeS004G037082F00LogP2 q11EdgeS004G037082F00LogP3 q11EdgeS004G037082F00LogP2_exact hBridge19
theorem q11EdgeS004G037082F00LogP4_exact : (q11EdgeS004G037082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082F00LogP4 := by
  have hBridge1 : q11EdgeS004G037082F00LogP4 = N3.frac (227421405278556099083367790153531119070505838280460697014900292542608713718250404875390625) (673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961) := rfl
  have hBridge2 : q11EdgeS004G037082F00LogP3 = N3.frac (10414142215211191980491447595227146457905589470101191167823996265625) (743186742197599969409660399547441100376330655498146804995332150023431321) := rfl
  have hBridge3 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt4 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge8 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge10 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge9.trans hBridge8
  have hInt11 : (743186742197599969409660399547441100376330655498146804995332150023431321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10414142215211191980491447595227146457905589470101191167823996265625 : Int) * (21837747226687372638025 : Int) * (673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961 : Int) = (227421405278556099083367790153531119070505838280460697014900292542608713718250404875390625 : Int) * 743186742197599969409660399547441100376330655498146804995332150023431321 * 905800698411336521856841 := rfl
  have hBridge15 : (q11EdgeS004G037082F00LogP3 * (q11EdgeS004G037082F00LogY ^ 2)) = N3.frac (227421405278556099083367790153531119070505838280460697014900292542608713718250404875390625) (673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227421405278556099083367790153531119070505838280460697014900292542608713718250404875390625 : Int) * 673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961 = (227421405278556099083367790153531119070505838280460697014900292542608713718250404875390625 : Int) * 673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961 := rfl
  have hBridge19 : (q11EdgeS004G037082F00LogP3 * (q11EdgeS004G037082F00LogY ^ 2)) = q11EdgeS004G037082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 3 q11EdgeS004G037082F00LogP3 q11EdgeS004G037082F00LogP4 q11EdgeS004G037082F00LogP3_exact hBridge19
theorem q11EdgeS004G037082F00LogP5_exact : (q11EdgeS004G037082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082F00LogP5 := by
  have hBridge1 : q11EdgeS004G037082F00LogP5 = N3.frac (4966371162411133461332869867952912111905761873410359180269169643258404181621508110904804284146877825308603515625) (609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201) := rfl
  have hBridge2 : q11EdgeS004G037082F00LogP4 = N3.frac (227421405278556099083367790153531119070505838280460697014900292542608713718250404875390625) (673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961) := rfl
  have hBridge3 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt4 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge8 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge10 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge9.trans hBridge8
  have hInt11 : (673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227421405278556099083367790153531119070505838280460697014900292542608713718250404875390625 : Int) * (21837747226687372638025 : Int) * (609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201 : Int) = (4966371162411133461332869867952912111905761873410359180269169643258404181621508110904804284146877825308603515625 : Int) * 673179070132631955841726575191040920765025593518859536137054512134797761285955760820801157516961 * 905800698411336521856841 := rfl
  have hBridge15 : (q11EdgeS004G037082F00LogP4 * (q11EdgeS004G037082F00LogY ^ 2)) = N3.frac (4966371162411133461332869867952912111905761873410359180269169643258404181621508110904804284146877825308603515625) (609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4966371162411133461332869867952912111905761873410359180269169643258404181621508110904804284146877825308603515625 : Int) * 609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201 = (4966371162411133461332869867952912111905761873410359180269169643258404181621508110904804284146877825308603515625 : Int) * 609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201 := rfl
  have hBridge19 : (q11EdgeS004G037082F00LogP4 * (q11EdgeS004G037082F00LogY ^ 2)) = q11EdgeS004G037082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 4 q11EdgeS004G037082F00LogP4 q11EdgeS004G037082F00LogP5 q11EdgeS004G037082F00LogP4_exact hBridge19
theorem q11EdgeS004G037082F00LogP6_exact : (q11EdgeS004G037082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082F00LogP6 := by
  have hBridge1 : q11EdgeS004G037082F00LogP6 = N3.frac (108454358078643872864055483748454416864170679529325271897710238003494021185654666369920757358472966596634230114623441314513945556640625) (552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041) := rfl
  have hBridge2 : q11EdgeS004G037082F00LogP5 = N3.frac (4966371162411133461332869867952912111905761873410359180269169643258404181621508110904804284146877825308603515625) (609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201) := rfl
  have hBridge3 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hInt4 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge8 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge10 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge9.trans hBridge8
  have hInt11 : (609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4966371162411133461332869867952912111905761873410359180269169643258404181621508110904804284146877825308603515625 : Int) * (21837747226687372638025 : Int) * (552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041 : Int) = (108454358078643872864055483748454416864170679529325271897710238003494021185654666369920757358472966596634230114623441314513945556640625 : Int) * 609766071882032115473720374254070283123231399726636223700133324814332188273746025146648518792027293262033820840671380201 * 905800698411336521856841 := rfl
  have hBridge15 : (q11EdgeS004G037082F00LogP5 * (q11EdgeS004G037082F00LogY ^ 2)) = N3.frac (108454358078643872864055483748454416864170679529325271897710238003494021185654666369920757358472966596634230114623441314513945556640625) (552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108454358078643872864055483748454416864170679529325271897710238003494021185654666369920757358472966596634230114623441314513945556640625 : Int) * 552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041 = (108454358078643872864055483748454416864170679529325271897710238003494021185654666369920757358472966596634230114623441314513945556640625 : Int) * 552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041 := rfl
  have hBridge19 : (q11EdgeS004G037082F00LogP5 * (q11EdgeS004G037082F00LogY ^ 2)) = q11EdgeS004G037082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00LogY ^ 2) 5 q11EdgeS004G037082F00LogP5 q11EdgeS004G037082F00LogP6 q11EdgeS004G037082F00LogP5_exact hBridge19
def q11EdgeS004G037082F00LogPositive : QI := ⟨((485535868871 : Rat) / 274877906944), ((242767934453 : Rat) / 137438953472)⟩
theorem q11EdgeS004G037082F00LogPositive_exact : logPos q11EdgeS004G037082F00LogArgument q11EdgeS004G037082F00LogK = q11EdgeS004G037082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082F00LogArgument q11EdgeS004G037082F00LogK q11EdgeS004G037082F00LogDown q11EdgeS004G037082F00LogUp q11EdgeS004G037082F00LogY q11EdgeS004G037082F00LogH0 q11EdgeS004G037082F00LogP6 q11EdgeS004G037082F00LogPositive
    q11EdgeS004G037082F00LogDown_exact q11EdgeS004G037082F00LogUp_exact q11EdgeS004G037082F00LogY_exact q11EdgeS004G037082F00LogH0_exact q11EdgeS004G037082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F00LogDown = N3.frac (401979810333) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G037082F00LogUp = N3.frac (803959620667) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082F00LogY = N3.frac (-147776003555) (951735624221) := rfl
  have hBridge7 : q11EdgeS004G037082F00LogH0 = N3.frac (426013737010504076167242493317946625485977115786759609069570969007464442142250441291800424560232425070126069998723028143068) (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293) := rfl
  have hBridge8 : q11EdgeS004G037082F00LogP6 = N3.frac (108454358078643872864055483748454416864170679529325271897710238003494021185654666369920757358472966596634230114623441314513945556640625) (552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (401979810333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401979810332 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (951735624221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951735624220 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-147776003555 : Int) * 1 < (0 : Int) * 951735624221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147776003554 rfl
  have hBridge16 : q11EdgeS004G037082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G037082F00LogY) = N3.frac (147776003555) (951735624221) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-147776003555) (951735624221))
  have hInt18 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-147776003555 : Int) * (426013737010504076167242493317946625485977115786759609069570969007464442142250441291800424560232425070126069998723028143068 : Int) * (402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753 : Int) = (-62954607514943085432032417467099944273116007865152834611795329758371860223549293028037418332163416158789221244429473052330381816606740 : Int) * 951735624221 * 422567887814248256023288219358070706204399360010558903024192394096332206473705995426627423522874914230589437842585266479293 := rfl
  have hBridge22 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogH0) = N3.frac (-62954607514943085432032417467099944273116007865152834611795329758371860223549293028037418332163416158789221244429473052330381816606740) (402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-62954607514943085432032417467099944273116007865152834611795329758371860223549293028037418332163416158789221244429473052330381816606740 : Int) * (402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753 : Int) = (-125909215029886170864064834934199888546232015730305669223590659516743720447098586056074836664326832317578442488858946104660763633213480 : Int) * 1 * 402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogH0)) = N3.frac (-125909215029886170864064834934199888546232015730305669223590659516743720447098586056074836664326832317578442488858946104660763633213480) (402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (525668838399294383800735286390129547381576144108826161552509742040317914175517917290473685001640634112753927214230176260155970519033660159336057494121498061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147776003555 : Int) * (108454358078643872864055483748454416864170679529325271897710238003494021185654666369920757358472966596634230114623441314513945556640625 : Int) * (525668838399294383800735286390129547381576144108826161552509742040317914175517917290473685001640634112753927214230176260155970519033660159336057494121498061 : Int) = (16026951604984919925937631198128844632275138290252337106707369727564228577152549292483748784473993521155616240453281721179946691675201453857421875 : Int) * 951735624221 * 552326533778281919008776099242860777321185901433530954322772519372444114158962876082636672836550173534196024654818274209562562217089326803805041 := rfl
  have hBridge32 : ((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) = N3.frac (16026951604984919925937631198128844632275138290252337106707369727564228577152549292483748784473993521155616240453281721179946691675201453857421875) (525668838399294383800735286390129547381576144108826161552509742040317914175517917290473685001640634112753927214230176260155970519033660159336057494121498061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (951735624221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-147776003555 : Int) * (-147776003555 : Int) * (905800698411336521856841 : Int) = (21837747226687372638025 : Int) * 951735624221 * 951735624221 := rfl
  have hBridge37 : (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) = N3.frac (21837747226687372638025) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G037082F00LogY ^ 2) = (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogY) := pow_two q11EdgeS004G037082F00LogY
  have hBridge39 : (q11EdgeS004G037082F00LogY ^ 2) = N3.frac (21837747226687372638025) (905800698411336521856841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 905800698411336521856841 - (21837747226687372638025 : Int) * 1) * (905800698411336521856841 : Int) = (883962951184649149218816 : Int) * 1 * 905800698411336521856841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2)) = N3.frac (883962951184649149218816) (905800698411336521856841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (525668838399294383800735286390129547381576144108826161552509742040317914175517917290473685001640634112753927214230176260155970519033660159336057494121498061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (905800698411336521856841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (512995605492713867959815219240080564219260218999729219503163233705864328253138186436135095279454950830388487249816597682127423699443568983819620469530689536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (883962951184649149218816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16026951604984919925937631198128844632275138290252337106707369727564228577152549292483748784473993521155616240453281721179946691675201453857421875 : Int) * 905800698411336521856841 * (512995605492713867959815219240080564219260218999729219503163233705864328253138186436135095279454950830388487249816597682127423699443568983819620469530689536 : Int) = (16026951604984919925937631198128844632275138290252337106707369727564228577152549292483748784473993521155616240453281721179946691675201453857421875 : Int) * 525668838399294383800735286390129547381576144108826161552509742040317914175517917290473685001640634112753927214230176260155970519033660159336057494121498061 * (883962951184649149218816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) / ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2))) = N3.frac (16026951604984919925937631198128844632275138290252337106707369727564228577152549292483748784473993521155616240453281721179946691675201453857421875) (512995605492713867959815219240080564219260218999729219503163233705864328253138186436135095279454950830388487249816597682127423699443568983819620469530689536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (512995605492713867959815219240080564219260218999729219503163233705864328253138186436135095279454950830388487249816597682127423699443568983819620469530689536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (256497802746356933979907609620040282109630109499864609751581616852932164126569093218067547639727475415194243624908298841063711849721784491909810234765344768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16026951604984919925937631198128844632275138290252337106707369727564228577152549292483748784473993521155616240453281721179946691675201453857421875 : Int) * (256497802746356933979907609620040282109630109499864609751581616852932164126569093218067547639727475415194243624908298841063711849721784491909810234765344768 : Int) = (16026951604984919925937631198128844632275138290252337106707369727564228577152549292483748784473993521155616240453281721179946691675201453857421875 : Int) * 1 * 512995605492713867959815219240080564219260218999729219503163233705864328253138186436135095279454950830388487249816597682127423699443568983819620469530689536 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) / ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2)))) = N3.frac (16026951604984919925937631198128844632275138290252337106707369727564228577152549292483748784473993521155616240453281721179946691675201453857421875) (256497802746356933979907609620040282109630109499864609751581616852932164126569093218067547639727475415194243624908298841063711849721784491909810234765344768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G037082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G037082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G037082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G037082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((803959620667 : Int) * 549755813888 - (401979810333 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G037082F00LogUp - q11EdgeS004G037082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (803959620666 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (401979810333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (803959620666 : Int) = (1 : Int) * 1099511627776 * (401979810333 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G037082F00LogUp - q11EdgeS004G037082F00LogDown) / q11EdgeS004G037082F00LogDown) = N3.frac (1) (803959620666) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (256497802746356933979907609620040282109630109499864609751581616852932164126569093218067547639727475415194243624908298841063711849721784491909810234765344768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-125909215029886170864064834934199888546232015730305669223590659516743720447098586056074836664326832317578442488858946104660763633213480 : Int) * 256497802746356933979907609620040282109630109499864609751581616852932164126569093218067547639727475415194243624908298841063711849721784491909810234765344768 - (16026951604984919925937631198128844632275138290252337106707369727564228577152549292483748784473993521155616240453281721179946691675201453857421875 : Int) * 402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753) * (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 : Int) = (-18549846886895686191612585362335086659836937092148538807082112919734583133414169885075874130288938002672963986934186669568437131931484932973629347923357926405 : Int) * 402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753 * 256497802746356933979907609620040282109630109499864609751581616852932164126569093218067547639727475415194243624908298841063711849721784491909810234765344768 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) / ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2))))) = N3.frac (-18549846886895686191612585362335086659836937092148538807082112919734583133414169885075874130288938002672963986934186669568437131931484932973629347923357926405) (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G037082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18549846886895686191612585362335086659836937092148538807082112919734583133414169885075874130288938002672963986934186669568437131931484932973629347923357926405 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408) * (28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000 : Int) = (49905361255155048169582832264098220666485996645509746122143877904001222869620543209575186798429330064430207358841076964708637673497440184210449614688532524102430018505556279 : Int) * 59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) / ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2))))) + ((q11EdgeS004G037082F00LogK : Rat) * L2.lo)) = N3.frac (49905361255155048169582832264098220666485996645509746122143877904001222869620543209575186798429330064430207358841076964708637673497440184210449614688532524102430018505556279) (28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (256497802746356933979907609620040282109630109499864609751581616852932164126569093218067547639727475415194243624908298841063711849721784491909810234765344768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-125909215029886170864064834934199888546232015730305669223590659516743720447098586056074836664326832317578442488858946104660763633213480 : Int) * 256497802746356933979907609620040282109630109499864609751581616852932164126569093218067547639727475415194243624908298841063711849721784491909810234765344768 + (16026951604984919925937631198128844632275138290252337106707369727564228577152549292483748784473993521155616240453281721179946691675201453857421875 : Int) * 402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753) * (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 : Int) = (-18549846879491234550109552356551901046301410872037424916985533176435778319279496282431396357161446064245978980160291966479020976746349561419686276241229020155 : Int) * 402172912484643063244184836563748999483698322516022182720818752859673167734838832780591422131340295367751874557882368129087550325755753 * 256497802746356933979907609620040282109630109499864609751581616852932164126569093218067547639727475415194243624908298841063711849721784491909810234765344768 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) / ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2))))) = N3.frac (-18549846879491234550109552356551901046301410872037424916985533176435778319279496282431396357161446064245978980160291966479020976746349561419686276241229020155) (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (803959620666 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18549846879491234550109552356551901046301410872037424916985533176435778319279496282431396357161446064245978980160291966479020976746349561419686276241229020155 : Int) * 803959620666 + (1 : Int) * 59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408) * (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 : Int) = (-18549846879417535584500651575373574282132006841234856162624514479441796331359462032504149202532178740444710193589562383790218876260825775394304938401491254267 : Int) * 59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 * 803959620666 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) / ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2))))) + ((q11EdgeS004G037082F00LogUp - q11EdgeS004G037082F00LogDown) / q11EdgeS004G037082F00LogDown)) = N3.frac (-18549846879417535584500651575373574282132006841234856162624514479441796331359462032504149202532178740444710193589562383790218876260825775394304938401491254267) (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G037082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18549846879417535584500651575373574282132006841234856162624514479441796331359462032504149202532178740444710193589562383790218876260825775394304938401491254267 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408) * (28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000 : Int) = (49905361258720908253777819925586151790673945933105671720269131631998141059915073082970537692163533233217388547357195694414900198341953413902995296562676062000919731455639241 : Int) * 59250992434408451749358657822229305167324555294468724852615353493027329913237460533373603504777046820909870277353817032285717437285732217631166164230794641408 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) / ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2))))) + ((q11EdgeS004G037082F00LogUp - q11EdgeS004G037082F00LogDown) / q11EdgeS004G037082F00LogDown)) + ((q11EdgeS004G037082F00LogK : Rat) * L2.hi)) = N3.frac (49905361258720908253777819925586151790673945933105671720269131631998141059915073082970537692163533233217388547357195694414900198341953413902995296562676062000919731455639241) (28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1942143475484 : Int) * 28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000 ≤ (49905361255155048169582832264098220666485996645509746122143877904001222869620543209575186798429330064430207358841076964708637673497440184210449614688532524102430018505556279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21451243099994405655431776314811934672042649435011558762109272472986312844689500654006914330871275618087801913149775375536234105657276052825346311171247004169987223667605504 rfl
  have hInt115 : (49905361255155048169582832264098220666485996645509746122143877904001222869620543209575186798429330064430207358841076964708637673497440184210449614688532524102430018505556279 : Int) * 1099511627776 < ((1942143475484 : Int)+1) * 28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6801831753143779726151751165422833798399433587329561410684761289481705645738212994490478087406964023535633239549607898678375725812132086227600811512656995830012776332394495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) / ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2))))) + ((q11EdgeS004G037082F00LogK : Rat) * L2.lo))) = N3.frac (1942143475484) 1099511627776 := root129_rdn_cert (1942143475484 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1942143475624 : Int)-1) * 28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000 < (49905361258720908253777819925586151790673945933105671720269131631998141059915073082970537692163533233217388547357195694414900198341953413902995296562676062000919731455639241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14978464108481931878152273096644844648528829469679995146642442812174408640818760673259493389686829740434338200949575292683850013027423415145115978748561541906691806531158015 rfl
  have hInt119 : (49905361258720908253777819925586151790673945933105671720269131631998141059915073082970537692163533233217388547357195694414900198341953413902995296562676062000919731455639241 : Int) * 1099511627776 ≤ (1942143475624 : Int) * 28253074853138185381583527480234768470442083022341120172794033762468018490427713648497392418278239641623435152699383274214609831469408139052947122683904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13274610744656253503431254383589923821913253552661125026151590950293609849608952975237899028591409901189096951749807981530759818441984723907831143935342458093308193468841984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) / ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2))))) + ((q11EdgeS004G037082F00LogUp - q11EdgeS004G037082F00LogDown) / q11EdgeS004G037082F00LogDown)) + ((q11EdgeS004G037082F00LogK : Rat) * L2.hi))) = N3.frac (1942143475624) 1099511627776 := root129_rup_cert (1942143475624 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G037082F00LogPositive.lo = N3.frac (485535868871) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G037082F00LogPositive.hi = N3.frac (242767934453) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1942143475484 : Int) * 274877906944 = (485535868871 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) / ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2))))) + ((q11EdgeS004G037082F00LogK : Rat) * L2.lo))) = q11EdgeS004G037082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1942143475624 : Int) * 137438953472 = (242767934453 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G037082F00LogY * q11EdgeS004G037082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082F00LogY) * q11EdgeS004G037082F00LogP6) / ((1 : Rat) - (q11EdgeS004G037082F00LogY ^ 2))))) + ((q11EdgeS004G037082F00LogUp - q11EdgeS004G037082F00LogDown) / q11EdgeS004G037082F00LogDown)) + ((q11EdgeS004G037082F00LogK : Rat) * L2.hi))) = q11EdgeS004G037082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G037082F00LogValue : QI := ⟨((485535868871 : Rat) / 274877906944), ((242767934453 : Rat) / 137438953472)⟩
theorem q11EdgeS004G037082F00LogValue_exact : logI q11EdgeS004G037082F00LogArgument = q11EdgeS004G037082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082F00LogArgument q11EdgeS004G037082F00LogK q11EdgeS004G037082F00LogPositive q11EdgeS004G037082F00LogValue q11EdgeS004G037082F00LogK_exact q11EdgeS004G037082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F00LogArgument = N3.frac (282640557174579620788120203610406385737096841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (282640557174579620788120203610406385737096841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282640557174579620788120203610406385737096840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082F00LogPositive.lo = N3.frac (485535868871) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G037082F00LogPositive.hi = N3.frac (242767934453) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G037082F00LogValue.lo = N3.frac (485535868871) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G037082F00LogValue.hi = N3.frac (242767934453) (137438953472) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (485535868871 : Int) * 274877906944 = (485535868871 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G037082F00LogPositive.lo = q11EdgeS004G037082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (242767934453 : Int) * 137438953472 = (242767934453 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G037082F00LogPositive.hi = q11EdgeS004G037082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082F00AtanMagnitude : Rat := ((5071501069357678281407 : Rat) / 2384194466950000000000)
def q11EdgeS004G037082F00AtanReduced : Rat := ((2384194466950000000000 : Rat) / 5071501069357678281407)
def q11EdgeS004G037082F00AtanRatio : Rat := ((-303112135457678281407 : Rat) / 12527196605665356562814)
def q11EdgeS004G037082F00AtanDown : Rat := ((-3325517751 : Rat) / 137438953472)
def q11EdgeS004G037082F00AtanUp : Rat := ((-26604142007 : Rat) / 1099511627776)
def q11EdgeS004G037082F00AtanIndex : Nat := 2
theorem q11EdgeS004G037082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082F00AtanArgument = q11EdgeS004G037082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082F00AtanArgument = N3.frac (5071501069357678281407) (2384194466950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt5 : (0 : Int) * 2384194466950000000000 ≤ (5071501069357678281407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5071501069357678281407 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082F00AtanMagnitude = N3.frac (5071501069357678281407) (2384194466950000000000) := rfl
  have hInt8 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5071501069357678281407 : Int) * 2384194466950000000000 = (5071501069357678281407 : Int) * 2384194466950000000000 := rfl
  have hBridge11 : q11EdgeS004G037082F00AtanArgument = q11EdgeS004G037082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082F00AtanMagnitude = q11EdgeS004G037082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G037082F00AtanMagnitude = N3.frac (5071501069357678281407) (2384194466950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt5 : (1 : Int) * 2384194466950000000000 < (5071501069357678281407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2687306602407678281406 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2384194466950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5071501069357678281407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5071501069357678281407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2384194466950000000000 * (5071501069357678281407 : Int) = (2384194466950000000000 : Int) * 1 * (5071501069357678281407 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G037082F00AtanMagnitude) = N3.frac (2384194466950000000000) (5071501069357678281407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G037082F00AtanReduced = N3.frac (2384194466950000000000) (5071501069357678281407) := rfl
  have hInt14 : (5071501069357678281407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5071501069357678281407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2384194466950000000000 : Int) * 5071501069357678281407 = (2384194466950000000000 : Int) * 5071501069357678281407 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G037082F00AtanMagnitude) = q11EdgeS004G037082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G037082F00AtanIndex_exact : atIdx q11EdgeS004G037082F00AtanReduced = q11EdgeS004G037082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G037082F00AtanReduced = N3.frac (2384194466950000000000) (5071501069357678281407) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5071501069357678281407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5071501069357678281406 rfl
  have hInt12 : (1 : Int) * 5071501069357678281407 ≤ (2384194466950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14002054666242321718593 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5071501069357678281407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5071501069357678281406 rfl
  have hInt24 : (3 : Int) * 5071501069357678281407 ≤ (2384194466950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3859052527526965155779 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (5071501069357678281407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5071501069357678281406 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2384194466950000000000 : Int) * 8 < (5 : Int) * 5071501069357678281407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6283949611188391407034 rfl
  have hBridge37 : q11EdgeS004G037082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G037082F00AtanIndex]
theorem q11EdgeS004G037082F00AtanRatio_exact : (q11EdgeS004G037082F00AtanReduced - (q11EdgeS004G037082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082F00AtanReduced * ((q11EdgeS004G037082F00AtanIndex : Rat) / 4)) = q11EdgeS004G037082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G037082F00AtanReduced = N3.frac (2384194466950000000000) (5071501069357678281407) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G037082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G037082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G037082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5071501069357678281407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10143002138715356562814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2384194466950000000000 : Int) * 2 - (1 : Int) * 5071501069357678281407) * (10143002138715356562814 : Int) = (-303112135457678281407 : Int) * 5071501069357678281407 * 2 := rfl
  have hBridge16 : (q11EdgeS004G037082F00AtanReduced - ((q11EdgeS004G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-303112135457678281407) (10143002138715356562814) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5071501069357678281407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5071501069357678281407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2384194466950000000000 : Int) * (1 : Int) * (5071501069357678281407 : Int) = (1192097233475000000000 : Int) * 5071501069357678281407 * 2 := rfl
  have hBridge22 : (q11EdgeS004G037082F00AtanReduced * ((q11EdgeS004G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1192097233475000000000) (5071501069357678281407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5071501069357678281407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5071501069357678281407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5071501069357678281407 + (1192097233475000000000 : Int) * 1) * (5071501069357678281407 : Int) = (6263598302832678281407 : Int) * 1 * 5071501069357678281407 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082F00AtanReduced * ((q11EdgeS004G037082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6263598302832678281407) (5071501069357678281407) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10143002138715356562814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5071501069357678281407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12527196605665356562814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6263598302832678281407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-303112135457678281407 : Int) * 5071501069357678281407 * (12527196605665356562814 : Int) = (-303112135457678281407 : Int) * 10143002138715356562814 * (6263598302832678281407 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082F00AtanReduced - ((q11EdgeS004G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082F00AtanReduced * ((q11EdgeS004G037082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-303112135457678281407) (12527196605665356562814) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082F00AtanRatio = N3.frac (-303112135457678281407) (12527196605665356562814) := rfl
  have hInt35 : (12527196605665356562814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12527196605665356562814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-303112135457678281407 : Int) * 12527196605665356562814 = (-303112135457678281407 : Int) * 12527196605665356562814 := rfl
  have hBridge38 : ((q11EdgeS004G037082F00AtanReduced - ((q11EdgeS004G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082F00AtanReduced * ((q11EdgeS004G037082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082F00AtanDown_exact : rdn q11EdgeS004G037082F00AtanRatio = q11EdgeS004G037082F00AtanDown := by
  have hBridge1 : q11EdgeS004G037082F00AtanRatio = N3.frac (-303112135457678281407) (12527196605665356562814) := rfl
  have hInt2 : 0 < (12527196605665356562814 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-26604142008 : Int) * 12527196605665356562814 ≤ (-303112135457678281407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3525469375525662529680 rfl
  have hInt4 : (-303112135457678281407 : Int) * 1099511627776 < ((-26604142008 : Int)+1) * 12527196605665356562814 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9001727230139694033133 rfl
  have hBridge5 : (rdn q11EdgeS004G037082F00AtanRatio) = N3.frac (-26604142008) 1099511627776 := root129_rdn_cert (-26604142008 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-26604142008 : Int) * 137438953472 = (-3325517751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082F00AtanRatio) = q11EdgeS004G037082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082F00AtanUp_exact : rup q11EdgeS004G037082F00AtanRatio = q11EdgeS004G037082F00AtanUp := by
  have hBridge1 : q11EdgeS004G037082F00AtanRatio = N3.frac (-303112135457678281407) (12527196605665356562814) := rfl
  have hInt2 : 0 < (12527196605665356562814 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-26604142007 : Int)-1) * 12527196605665356562814 < (-303112135457678281407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3525469375525662529679 rfl
  have hInt4 : (-303112135457678281407 : Int) * 1099511627776 ≤ (-26604142007 : Int) * 12527196605665356562814 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9001727230139694033134 rfl
  have hBridge5 : (rup q11EdgeS004G037082F00AtanRatio) = N3.frac (-26604142007) 1099511627776 := root129_rup_cert (-26604142007 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082F00AtanUp = N3.frac (-26604142007) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-26604142007 : Int) * 1099511627776 = (-26604142007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082F00AtanRatio) = q11EdgeS004G037082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082F00AtanH0 : Rat := ((925708800191271667625966451311869770496853118624395016668696490892462547380328740050380331155196126160392664160173 : Rat) / (385 * 2 ^ 370))
def q11EdgeS004G037082F00AtanH1 : Rat := ((48998967105977293533194250043028762387928334204279411750585492419359838661972611514378636201 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS004G037082F00AtanH2 : Rat := ((518762041713350416023651179406692025108175097213792760014661753927053 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G037082F00AtanH3 : Rat := ((3923144756412661265626315054864550797037716071 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G037082F00AtanH4 : Rat := ((207684593631454444520615 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G037082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082F00AtanP1 : Rat := ((11059068312216098001 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G037082F00AtanP2 : Rat := ((122302991934262214454337986970036196001 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G037082F00AtanP3 : Rat := ((1352557142589420275044230790591611933450269089165460294001 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G037082F00AtanP4 : Rat := ((14958021836072208284943822819832331726650420658049192645361409524090488392001 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G037082F00AtanP5 : Rat := ((165421785300742615805575651548982223459935863042200048451513352945850623317280409256937120490001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G037082F00AtanP6 : Rat := ((1829410823969657369648773704055198926271087316596593918186625199120803661209989876975253060584381979068897356588001 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G037082F00AtanH6_exact : hsum (-q11EdgeS004G037082F00AtanDown ^ 2) 6 0 = q11EdgeS004G037082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge8 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (-11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082F00AtanH5_exact : hsum (-q11EdgeS004G037082F00AtanDown ^ 2) 5 1 = q11EdgeS004G037082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge8 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (-11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11059068312216098001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH6)) = q11EdgeS004G037082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F00AtanDown ^ 2) 5 0 q11EdgeS004G037082F00AtanH6 q11EdgeS004G037082F00AtanH5 q11EdgeS004G037082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8ad199233eb29a8 : q11EdgeS004G037082F00AtanH4 = N3.frac (207684593631454444520615) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanH4_exact : hsum (-q11EdgeS004G037082F00AtanDown ^ 2) 4 2 = q11EdgeS004G037082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge8 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (-11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F00AtanH4 = N3.frac (207684593631454444520615) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b8ad199233eb29a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11059068312216098001 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-11059068312216098001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH5) = N3.frac (-11059068312216098001) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-11059068312216098001 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207684593631454444520615 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH5)) = N3.frac (207684593631454444520615) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207684593631454444520615 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207684593631454444520615 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH5)) = q11EdgeS004G037082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F00AtanDown ^ 2) 4 1 q11EdgeS004G037082F00AtanH5 q11EdgeS004G037082F00AtanH4 q11EdgeS004G037082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9d452eaf1153ff6d : q11EdgeS004G037082F00AtanH3 = N3.frac (3923144756412661265626315054864550797037716071) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanH3_exact : hsum (-q11EdgeS004G037082F00AtanDown ^ 2) 3 3 = q11EdgeS004G037082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge8 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (-11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F00AtanH3 = N3.frac (3923144756412661265626315054864550797037716071) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9d452eaf1153ff6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F00AtanH4 = N3.frac (207684593631454444520615) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b8ad199233eb29a8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11059068312216098001 : Int) * (207684593631454444520615 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-255199789818343897710194445937261144976735 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH4) = N3.frac (-255199789818343897710194445937261144976735) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-255199789818343897710194445937261144976735 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3923144756412661265626315054864550797037716071 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH4)) = N3.frac (3923144756412661265626315054864550797037716071) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3923144756412661265626315054864550797037716071 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3923144756412661265626315054864550797037716071 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH4)) = q11EdgeS004G037082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F00AtanDown ^ 2) 3 2 q11EdgeS004G037082F00AtanH4 q11EdgeS004G037082F00AtanH3 q11EdgeS004G037082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_967269c5b5065f22 : q11EdgeS004G037082F00AtanH2 = N3.frac (518762041713350416023651179406692025108175097213792760014661753927053) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanH2_exact : hsum (-q11EdgeS004G037082F00AtanDown ^ 2) 2 4 = q11EdgeS004G037082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge8 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (-11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F00AtanH2 = N3.frac (518762041713350416023651179406692025108175097213792760014661753927053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_967269c5b5065f22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F00AtanH3 = N3.frac (3923144756412661265626315054864550797037716071) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9d452eaf1153ff6d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11059068312216098001 : Int) * (3923144756412661265626315054864550797037716071 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-43386325859880004737772203687173071867986584022652049316548674071 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH3) = N3.frac (-43386325859880004737772203687173071867986584022652049316548674071) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-43386325859880004737772203687173071867986584022652049316548674071 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518762041713350416023651179406692025108175097213792760014661753927053 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH3)) = N3.frac (518762041713350416023651179406692025108175097213792760014661753927053) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518762041713350416023651179406692025108175097213792760014661753927053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518762041713350416023651179406692025108175097213792760014661753927053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH3)) = q11EdgeS004G037082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F00AtanDown ^ 2) 2 3 q11EdgeS004G037082F00AtanH3 q11EdgeS004G037082F00AtanH2 q11EdgeS004G037082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_08dc1d9ca6f38081 : q11EdgeS004G037082F00AtanH1 = N3.frac (48998967105977293533194250043028762387928334204279411750585492419359838661972611514378636201) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanH1_exact : hsum (-q11EdgeS004G037082F00AtanDown ^ 2) 1 5 = q11EdgeS004G037082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge8 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (-11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F00AtanH1 = N3.frac (48998967105977293533194250043028762387928334204279411750585492419359838661972611514378636201) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_08dc1d9ca6f38081
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F00AtanH2 = N3.frac (518762041713350416023651179406692025108175097213792760014661753927053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_967269c5b5065f22
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11059068312216098001 : Int) * (518762041713350416023651179406692025108175097213792760014661753927053 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-5737024857092639213408111440633204124208006102393093448879047743320454527559326053121053 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH2) = N3.frac (-5737024857092639213408111440633204124208006102393093448879047743320454527559326053121053) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-5737024857092639213408111440633204124208006102393093448879047743320454527559326053121053 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48998967105977293533194250043028762387928334204279411750585492419359838661972611514378636201 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH2)) = N3.frac (48998967105977293533194250043028762387928334204279411750585492419359838661972611514378636201) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48998967105977293533194250043028762387928334204279411750585492419359838661972611514378636201 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48998967105977293533194250043028762387928334204279411750585492419359838661972611514378636201 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH2)) = q11EdgeS004G037082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F00AtanDown ^ 2) 1 4 q11EdgeS004G037082F00AtanH2 q11EdgeS004G037082F00AtanH1 q11EdgeS004G037082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3b70ef85a5d1aa84 : q11EdgeS004G037082F00AtanH0 = N3.frac (925708800191271667625966451311869770496853118624395016668696490892462547380328740050380331155196126160392664160173) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanH0_exact : hsum (-q11EdgeS004G037082F00AtanDown ^ 2) 0 6 = q11EdgeS004G037082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge8 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (-11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082F00AtanH0 = N3.frac (925708800191271667625966451311869770496853118624395016668696490892462547380328740050380331155196126160392664160173) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3b70ef85a5d1aa84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082F00AtanH1 = N3.frac (48998967105977293533194250043028762387928334204279411750585492419359838661972611514378636201) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_08dc1d9ca6f38081
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11059068312216098001 : Int) * (48998967105977293533194250043028762387928334204279411750585492419359838661972611514378636201 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-180627641484344137182379166358459175735969457221009158945901724395538680854492700748361968015087322917380778067 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH1) = N3.frac (-180627641484344137182379166358459175735969457221009158945901724395538680854492700748361968015087322917380778067) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-180627641484344137182379166358459175735969457221009158945901724395538680854492700748361968015087322917380778067 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925708800191271667625966451311869770496853118624395016668696490892462547380328740050380331155196126160392664160173 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH1)) = N3.frac (925708800191271667625966451311869770496853118624395016668696490892462547380328740050380331155196126160392664160173) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925708800191271667625966451311869770496853118624395016668696490892462547380328740050380331155196126160392664160173 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925708800191271667625966451311869770496853118624395016668696490892462547380328740050380331155196126160392664160173 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082F00AtanDown ^ 2)) * q11EdgeS004G037082F00AtanH1)) = q11EdgeS004G037082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082F00AtanDown ^ 2) 0 5 q11EdgeS004G037082F00AtanH1 q11EdgeS004G037082F00AtanH0 q11EdgeS004G037082F00AtanH1_exact hBridge33
theorem q11EdgeS004G037082F00AtanP0_exact : (q11EdgeS004G037082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G037082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa1081fff3d900ee : q11EdgeS004G037082F00AtanP1 = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanP1_exact : (q11EdgeS004G037082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G037082F00AtanP1 = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fa1081fff3d900ee
  have hBridge2 : q11EdgeS004G037082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge10 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11059068312216098001 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F00AtanP0 * (q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11059068312216098001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (11059068312216098001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F00AtanP0 * (q11EdgeS004G037082F00AtanDown ^ 2)) = q11EdgeS004G037082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00AtanDown ^ 2) 0 q11EdgeS004G037082F00AtanP0 q11EdgeS004G037082F00AtanP1 q11EdgeS004G037082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b6092d6e04f5f0b8 : q11EdgeS004G037082F00AtanP2 = N3.frac (122302991934262214454337986970036196001) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanP2_exact : (q11EdgeS004G037082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G037082F00AtanP2 = N3.frac (122302991934262214454337986970036196001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b6092d6e04f5f0b8
  have hBridge2 : q11EdgeS004G037082F00AtanP1 = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fa1081fff3d900ee
  have hBridge3 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge10 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11059068312216098001 : Int) * (11059068312216098001 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (122302991934262214454337986970036196001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F00AtanP1 * (q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (122302991934262214454337986970036196001) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122302991934262214454337986970036196001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (122302991934262214454337986970036196001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F00AtanP1 * (q11EdgeS004G037082F00AtanDown ^ 2)) = q11EdgeS004G037082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00AtanDown ^ 2) 1 q11EdgeS004G037082F00AtanP1 q11EdgeS004G037082F00AtanP2 q11EdgeS004G037082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_34441383d1c3d571 : q11EdgeS004G037082F00AtanP3 = N3.frac (1352557142589420275044230790591611933450269089165460294001) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanP3_exact : (q11EdgeS004G037082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G037082F00AtanP3 = N3.frac (1352557142589420275044230790591611933450269089165460294001) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_34441383d1c3d571
  have hBridge2 : q11EdgeS004G037082F00AtanP2 = N3.frac (122302991934262214454337986970036196001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b6092d6e04f5f0b8
  have hBridge3 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge10 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122302991934262214454337986970036196001 : Int) * (11059068312216098001 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1352557142589420275044230790591611933450269089165460294001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F00AtanP2 * (q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (1352557142589420275044230790591611933450269089165460294001) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1352557142589420275044230790591611933450269089165460294001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1352557142589420275044230790591611933450269089165460294001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F00AtanP2 * (q11EdgeS004G037082F00AtanDown ^ 2)) = q11EdgeS004G037082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00AtanDown ^ 2) 2 q11EdgeS004G037082F00AtanP2 q11EdgeS004G037082F00AtanP3 q11EdgeS004G037082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5f54f456f137f391 : q11EdgeS004G037082F00AtanP4 = N3.frac (14958021836072208284943822819832331726650420658049192645361409524090488392001) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanP4_exact : (q11EdgeS004G037082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G037082F00AtanP4 = N3.frac (14958021836072208284943822819832331726650420658049192645361409524090488392001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5f54f456f137f391
  have hBridge2 : q11EdgeS004G037082F00AtanP3 = N3.frac (1352557142589420275044230790591611933450269089165460294001) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_34441383d1c3d571
  have hBridge3 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge10 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1352557142589420275044230790591611933450269089165460294001 : Int) * (11059068312216098001 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (14958021836072208284943822819832331726650420658049192645361409524090488392001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F00AtanP3 * (q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (14958021836072208284943822819832331726650420658049192645361409524090488392001) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14958021836072208284943822819832331726650420658049192645361409524090488392001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (14958021836072208284943822819832331726650420658049192645361409524090488392001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F00AtanP3 * (q11EdgeS004G037082F00AtanDown ^ 2)) = q11EdgeS004G037082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00AtanDown ^ 2) 3 q11EdgeS004G037082F00AtanP3 q11EdgeS004G037082F00AtanP4 q11EdgeS004G037082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a3c5892e7f143ec9 : q11EdgeS004G037082F00AtanP5 = N3.frac (165421785300742615805575651548982223459935863042200048451513352945850623317280409256937120490001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanP5_exact : (q11EdgeS004G037082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G037082F00AtanP5 = N3.frac (165421785300742615805575651548982223459935863042200048451513352945850623317280409256937120490001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a3c5892e7f143ec9
  have hBridge2 : q11EdgeS004G037082F00AtanP4 = N3.frac (14958021836072208284943822819832331726650420658049192645361409524090488392001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5f54f456f137f391
  have hBridge3 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge10 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14958021836072208284943822819832331726650420658049192645361409524090488392001 : Int) * (11059068312216098001 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (165421785300742615805575651548982223459935863042200048451513352945850623317280409256937120490001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F00AtanP4 * (q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (165421785300742615805575651548982223459935863042200048451513352945850623317280409256937120490001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165421785300742615805575651548982223459935863042200048451513352945850623317280409256937120490001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (165421785300742615805575651548982223459935863042200048451513352945850623317280409256937120490001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F00AtanP4 * (q11EdgeS004G037082F00AtanDown ^ 2)) = q11EdgeS004G037082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00AtanDown ^ 2) 4 q11EdgeS004G037082F00AtanP4 q11EdgeS004G037082F00AtanP5 q11EdgeS004G037082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_06d1aeac7006fabb : q11EdgeS004G037082F00AtanP6 = N3.frac (1829410823969657369648773704055198926271087316596593918186625199120803661209989876975253060584381979068897356588001) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanP6_exact : (q11EdgeS004G037082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G037082F00AtanP6 = N3.frac (1829410823969657369648773704055198926271087316596593918186625199120803661209989876975253060584381979068897356588001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_06d1aeac7006fabb
  have hBridge2 : q11EdgeS004G037082F00AtanP5 = N3.frac (165421785300742615805575651548982223459935863042200048451513352945850623317280409256937120490001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a3c5892e7f143ec9
  have hBridge3 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3325517751 : Int) * (-3325517751 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11059068312216098001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082F00AtanDown ^ 2) = (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanDown) := pow_two q11EdgeS004G037082F00AtanDown
  have hBridge10 : (q11EdgeS004G037082F00AtanDown ^ 2) = N3.frac (11059068312216098001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165421785300742615805575651548982223459935863042200048451513352945850623317280409256937120490001 : Int) * (11059068312216098001 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1829410823969657369648773704055198926271087316596593918186625199120803661209989876975253060584381979068897356588001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082F00AtanP5 * (q11EdgeS004G037082F00AtanDown ^ 2)) = N3.frac (1829410823969657369648773704055198926271087316596593918186625199120803661209989876975253060584381979068897356588001) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1829410823969657369648773704055198926271087316596593918186625199120803661209989876975253060584381979068897356588001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1829410823969657369648773704055198926271087316596593918186625199120803661209989876975253060584381979068897356588001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082F00AtanP5 * (q11EdgeS004G037082F00AtanDown ^ 2)) = q11EdgeS004G037082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082F00AtanDown ^ 2) 5 q11EdgeS004G037082F00AtanP5 q11EdgeS004G037082F00AtanP6 q11EdgeS004G037082F00AtanP5_exact hBridge19
def q11EdgeS004G037082F00AtanSeries : QI := ⟨((-755956305964921538373879498451413333461015235607231146304865532373836542419404330321740765137889574240061284006328553652341213759028788124488427351 : Rat) / (5005 * 2 ^ 481)), ((-755956305936501008563730078755051662715665109803991301308239328628113129717582551258164919681650806148339525451999911023432437380200175981283121321 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS004G037082F00AtanShifted : QI := ⟨((1309626590643411706268663579510740636700726098873489371374542984201125962831913772553140400899018257089869016996806554372704187918549618625693265727012822446374489 : Rat) / (477313995361328125 * 2 ^ 481)), ((261925318129224419841100691569815988381814682247107493410139036429798094748426248548817506917814527538524455381592340332781702222216887310770762601780541397690043 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS004G037082F00AtanPositive : QI := ⟨((674303393412841726806528416116142489000843128482112893150754992097707919361618129312337555408339885026036640033650852036543155280230124442359518424502785529059653 : Rat) / (95462799072265625 * 2 ^ 481)), ((3371516967066919026984382501649699353360131556509744440626353296078347257866747600951133622844936757592126573190745903174427200452624267795361006834399194370408871 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G037082F00AtanValue : QI := ⟨((1243921840815 : Rat) / 1099511627776), ((1243921840817 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7a8cc3e70de70b88 : q11EdgeS004G037082F00AtanSeries.lo = N3.frac (-755956305964921538373879498451413333461015235607231146304865532373836542419404330321740765137889574240061284006328553652341213759028788124488427351) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69fb817b7596fdfc : q11EdgeS004G037082F00AtanSeries.hi = N3.frac (-755956305936501008563730078755051662715665109803991301308239328628113129717582551258164919681650806148339525451999911023432437380200175981283121321) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanSeries_exact : atser q11EdgeS004G037082F00AtanRatio = q11EdgeS004G037082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082F00AtanRatio q11EdgeS004G037082F00AtanDown q11EdgeS004G037082F00AtanUp q11EdgeS004G037082F00AtanH0 q11EdgeS004G037082F00AtanP6 q11EdgeS004G037082F00AtanSeries
    q11EdgeS004G037082F00AtanDown_exact q11EdgeS004G037082F00AtanUp_exact q11EdgeS004G037082F00AtanH0_exact q11EdgeS004G037082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F00AtanDown = N3.frac (-3325517751) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G037082F00AtanUp = N3.frac (-26604142007) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082F00AtanH0 = N3.frac (925708800191271667625966451311869770496853118624395016668696490892462547380328740050380331155196126160392664160173) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3b70ef85a5d1aa84
  have hBridge7 : q11EdgeS004G037082F00AtanP6 = N3.frac (1829410823969657369648773704055198926271087316596593918186625199120803661209989876975253060584381979068897356588001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_06d1aeac7006fabb
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3325517751 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3325517750 rfl
  have hBridge11 : q11EdgeS004G037082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-3325517751 : Int) * (925708800191271667625966451311869770496853118624395016668696490892462547380328740050380331155196126160392664160173 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-3078461047292986125953523462368100158787581135625134329567691066494294033415961773253004425557863053432821277794836818730923 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanH0) = N3.frac (-3078461047292986125953523462368100158787581135625134329567691066494294033415961773253004425557863053432821277794836818730923) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G037082F00AtanDown) = N3.frac (3325517751) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3325517751) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3325517751 : Int) * (1829410823969657369648773704055198926271087316596593918186625199120803661209989876975253060584381979068897356588001 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (6083738168982631868154965588217584713150641109412929981068263830460142168739611474411510240690440704758128611330374119105751 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G037082F00AtanDown) * q11EdgeS004G037082F00AtanP6) = N3.frac (6083738168982631868154965588217584713150641109412929981068263830460142168739611474411510240690440704758128611330374119105751) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6083738168982631868154965588217584713150641109412929981068263830460142168739611474411510240690440704758128611330374119105751 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (6083738168982631868154965588217584713150641109412929981068263830460142168739611474411510240690440704758128611330374119105751 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G037082F00AtanDown) * q11EdgeS004G037082F00AtanP6) / (13 : Rat)) = N3.frac (6083738168982631868154965588217584713150641109412929981068263830460142168739611474411510240690440704758128611330374119105751) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-3078461047292986125953523462368100158787581135625134329567691066494294033415961773253004425557863053432821277794836818730923 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (6083738168982631868154965588217584713150641109412929981068263830460142168739611474411510240690440704758128611330374119105751 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-755956305964921538373879498451413333461015235607231146304865532373836542419404330321740765137889574240061284006328553652341213759028788124488427351 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanH0) - (((-q11EdgeS004G037082F00AtanDown) * q11EdgeS004G037082F00AtanP6) / (13 : Rat))) = N3.frac (-755956305964921538373879498451413333461015235607231146304865532373836542419404330321740765137889574240061284006328553652341213759028788124488427351) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-3078461047292986125953523462368100158787581135625134329567691066494294033415961773253004425557863053432821277794836818730923 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (6083738168982631868154965588217584713150641109412929981068263830460142168739611474411510240690440704758128611330374119105751 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-755956305964921538369195020061296706922535912104303606075739538719588586333981767172286455667960073404764421120996914309677454728304400052776999081 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanH0) + (((-q11EdgeS004G037082F00AtanDown) * q11EdgeS004G037082F00AtanP6) / (13 : Rat))) = N3.frac (-755956305964921538369195020061296706922535912104303606075739538719588586333981767172286455667960073404764421120996914309677454728304400052776999081) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26604142007 : Int) * 137438953472 - (-3325517751 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G037082F00AtanUp - q11EdgeS004G037082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-755956305964921538369195020061296706922535912104303606075739538719588586333981767172286455667960073404764421120996914309677454728304400052776999081 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-755956305936501008563730078755051662715665109803991301308239328628113129717582551258164919681650806148339525451999911023432437380200175981283121321 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanH0) + (((-q11EdgeS004G037082F00AtanDown) * q11EdgeS004G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G037082F00AtanUp - q11EdgeS004G037082F00AtanDown)) = N3.frac (-755956305936501008563730078755051662715665109803991301308239328628113129717582551258164919681650806148339525451999911023432437380200175981283121321) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G037082F00AtanSeries.lo = N3.frac (-755956305964921538373879498451413333461015235607231146304865532373836542419404330321740765137889574240061284006328553652341213759028788124488427351) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7a8cc3e70de70b88
  have hBridge53 : q11EdgeS004G037082F00AtanSeries.hi = N3.frac (-755956305936501008563730078755051662715665109803991301308239328628113129717582551258164919681650806148339525451999911023432437380200175981283121321) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_69fb817b7596fdfc
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-755956305964921538373879498451413333461015235607231146304865532373836542419404330321740765137889574240061284006328553652341213759028788124488427351 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-755956305964921538373879498451413333461015235607231146304865532373836542419404330321740765137889574240061284006328553652341213759028788124488427351 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanH0) - (((-q11EdgeS004G037082F00AtanDown) * q11EdgeS004G037082F00AtanP6) / (13 : Rat))) = q11EdgeS004G037082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-755956305936501008563730078755051662715665109803991301308239328628113129717582551258164919681650806148339525451999911023432437380200175981283121321 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-755956305936501008563730078755051662715665109803991301308239328628113129717582551258164919681650806148339525451999911023432437380200175981283121321 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G037082F00AtanDown * q11EdgeS004G037082F00AtanH0) + (((-q11EdgeS004G037082F00AtanDown) * q11EdgeS004G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G037082F00AtanUp - q11EdgeS004G037082F00AtanDown)) = q11EdgeS004G037082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_beadde1bec924af0 : q11EdgeS004G037082F00AtanShifted.lo = N3.frac (1309626590643411706268663579510740636700726098873489371374542984201125962831913772553140400899018257089869016996806554372704187918549618625693265727012822446374489) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3e1e4dc9719f7b2 : q11EdgeS004G037082F00AtanShifted.hi = N3.frac (261925318129224419841100691569815988381814682247107493410139036429798094748426248548817506917814527538524455381592340332781702222216887310770762601780541397690043) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanShifted_exact : atanS q11EdgeS004G037082F00AtanReduced = q11EdgeS004G037082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082F00AtanReduced q11EdgeS004G037082F00AtanRatio q11EdgeS004G037082F00AtanIndex q11EdgeS004G037082F00AtanSeries q11EdgeS004G037082F00AtanShifted
    q11EdgeS004G037082F00AtanIndex_exact q11EdgeS004G037082F00AtanRatio_exact q11EdgeS004G037082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082F00AtanSeries.lo = N3.frac (-755956305964921538373879498451413333461015235607231146304865532373836542419404330321740765137889574240061284006328553652341213759028788124488427351) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7a8cc3e70de70b88
  have hBridge9 : q11EdgeS004G037082F00AtanSeries.hi = N3.frac (-755956305936501008563730078755051662715665109803991301308239328628113129717582551258164919681650806148339525451999911023432437380200175981283121321) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_69fb817b7596fdfc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-755956305964921538373879498451413333461015235607231146304865532373836542419404330321740765137889574240061284006328553652341213759028788124488427351 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1309626590643411706268663579510740636700726098873489371374542984201125962831913772553140400899018257089869016996806554372704187918549618625693265727012822446374489 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G037082F00AtanSeries.lo) = N3.frac (1309626590643411706268663579510740636700726098873489371374542984201125962831913772553140400899018257089869016996806554372704187918549618625693265727012822446374489) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-755956305936501008563730078755051662715665109803991301308239328628113129717582551258164919681650806148339525451999911023432437380200175981283121321 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (261925318129224419841100691569815988381814682247107493410139036429798094748426248548817506917814527538524455381592340332781702222216887310770762601780541397690043 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G037082F00AtanSeries.hi) = N3.frac (261925318129224419841100691569815988381814682247107493410139036429798094748426248548817506917814527538524455381592340332781702222216887310770762601780541397690043) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082F00AtanShifted.lo = N3.frac (1309626590643411706268663579510740636700726098873489371374542984201125962831913772553140400899018257089869016996806554372704187918549618625693265727012822446374489) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_beadde1bec924af0
  have hBridge21 : q11EdgeS004G037082F00AtanShifted.hi = N3.frac (261925318129224419841100691569815988381814682247107493410139036429798094748426248548817506917814527538524455381592340332781702222216887310770762601780541397690043) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f3e1e4dc9719f7b2
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1309626590643411706268663579510740636700726098873489371374542984201125962831913772553140400899018257089869016996806554372704187918549618625693265727012822446374489 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1309626590643411706268663579510740636700726098873489371374542984201125962831913772553140400899018257089869016996806554372704187918549618625693265727012822446374489 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G037082F00AtanSeries.lo) = q11EdgeS004G037082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (261925318129224419841100691569815988381814682247107493410139036429798094748426248548817506917814527538524455381592340332781702222216887310770762601780541397690043 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (261925318129224419841100691569815988381814682247107493410139036429798094748426248548817506917814527538524455381592340332781702222216887310770762601780541397690043 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G037082F00AtanSeries.hi) = q11EdgeS004G037082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d5d4f37772d1197a : q11EdgeS004G037082F00AtanPositive.lo = N3.frac (674303393412841726806528416116142489000843128482112893150754992097707919361618129312337555408339885026036640033650852036543155280230124442359518424502785529059653) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eee8395b73c0ddd9 : q11EdgeS004G037082F00AtanPositive.hi = N3.frac (3371516967066919026984382501649699353360131556509744440626353296078347257866747600951133622844936757592126573190745903174427200452624267795361006834399194370408871) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082F00AtanPositive_exact : atanP q11EdgeS004G037082F00AtanMagnitude = q11EdgeS004G037082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082F00AtanMagnitude q11EdgeS004G037082F00AtanReduced q11EdgeS004G037082F00AtanShifted q11EdgeS004G037082F00AtanPositive
    q11EdgeS004G037082F00AtanReduced_exact q11EdgeS004G037082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F00AtanMagnitude = N3.frac (5071501069357678281407) (2384194466950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt7 : (1 : Int) * 2384194466950000000000 < (5071501069357678281407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2687306602407678281406 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G037082F00AtanShifted.lo = N3.frac (1309626590643411706268663579510740636700726098873489371374542984201125962831913772553140400899018257089869016996806554372704187918549618625693265727012822446374489) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_beadde1bec924af0
  have hBridge24 : q11EdgeS004G037082F00AtanShifted.hi = N3.frac (261925318129224419841100691569815988381814682247107493410139036429798094748426248548817506917814527538524455381592340332781702222216887310770762601780541397690043) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f3e1e4dc9719f7b2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) - (261925318129224419841100691569815988381814682247107493410139036429798094748426248548817506917814527538524455381592340332781702222216887310770762601780541397690043 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (674303393412841726806528416116142489000843128482112893150754992097707919361618129312337555408339885026036640033650852036543155280230124442359518424502785529059653 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082F00AtanShifted.hi) = N3.frac (674303393412841726806528416116142489000843128482112893150754992097707919361618129312337555408339885026036640033650852036543155280230124442359518424502785529059653) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (1309626590643411706268663579510740636700726098873489371374542984201125962831913772553140400899018257089869016996806554372704187918549618625693265727012822446374489 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3371516967066919026984382501649699353360131556509744440626353296078347257866747600951133622844936757592126573190745903174427200452624267795361006834399194370408871 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082F00AtanShifted.lo) = N3.frac (3371516967066919026984382501649699353360131556509744440626353296078347257866747600951133622844936757592126573190745903174427200452624267795361006834399194370408871) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G037082F00AtanPositive.lo = N3.frac (674303393412841726806528416116142489000843128482112893150754992097707919361618129312337555408339885026036640033650852036543155280230124442359518424502785529059653) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d5d4f37772d1197a
  have hBridge46 : q11EdgeS004G037082F00AtanPositive.hi = N3.frac (3371516967066919026984382501649699353360131556509744440626353296078347257866747600951133622844936757592126573190745903174427200452624267795361006834399194370408871) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eee8395b73c0ddd9
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (674303393412841726806528416116142489000843128482112893150754992097707919361618129312337555408339885026036640033650852036543155280230124442359518424502785529059653 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (674303393412841726806528416116142489000843128482112893150754992097707919361618129312337555408339885026036640033650852036543155280230124442359518424502785529059653 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082F00AtanShifted.hi) = q11EdgeS004G037082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3371516967066919026984382501649699353360131556509744440626353296078347257866747600951133622844936757592126573190745903174427200452624267795361006834399194370408871 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3371516967066919026984382501649699353360131556509744440626353296078347257866747600951133622844936757592126573190745903174427200452624267795361006834399194370408871 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082F00AtanShifted.lo) = q11EdgeS004G037082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G037082F00AtanValue_exact : atanI q11EdgeS004G037082F00AtanArgument = q11EdgeS004G037082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082F00AtanArgument q11EdgeS004G037082F00AtanMagnitude q11EdgeS004G037082F00AtanPositive q11EdgeS004G037082F00AtanValue
    q11EdgeS004G037082F00AtanMagnitude_exact q11EdgeS004G037082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F00AtanArgument = N3.frac (5071501069357678281407) (2384194466950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2384194466950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384194466949999999999 rfl
  have hInt7 : (0 : Int) * 2384194466950000000000 ≤ (5071501069357678281407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5071501069357678281407 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082F00AtanPositive.lo = N3.frac (674303393412841726806528416116142489000843128482112893150754992097707919361618129312337555408339885026036640033650852036543155280230124442359518424502785529059653) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d5d4f37772d1197a
  have hBridge10 : q11EdgeS004G037082F00AtanPositive.hi = N3.frac (3371516967066919026984382501649699353360131556509744440626353296078347257866747600951133622844936757592126573190745903174427200452624267795361006834399194370408871) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eee8395b73c0ddd9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1243921840815 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (674303393412841726806528416116142489000843128482112893150754992097707919361618129312337555408339885026036640033650852036543155280230124442359518424502785529059653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 244794047255826453511143613729039843932787798912035371683938006407851915148638006529948284197201048015049955278275940266395474681710671027432680502596420635721728 rfl
  have hInt13 : (674303393412841726806528416116142489000843128482112893150754992097707919361618129312337555408339885026036640033650852036543155280230124442359518424502785529059653 : Int) * 1099511627776 < ((1243921840815 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 351227661970077672391600455756235323924257706765690634253641361532096569378680067837656240256258780005234079079277165949719222518104616293962519497403579364278271 rfl
  have hBridge14 : (rdn q11EdgeS004G037082F00AtanPositive.lo) = N3.frac (1243921840815) 1099511627776 := root129_rdn_cert (1243921840815 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1243921840817 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3371516967066919026984382501649699353360131556509744440626353296078347257866747600951133622844936757592126573190745903174427200452624267795361006834399194370408871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1223970256430319419819439318865666050951074345102930779154007637698712490228789814530296424402149744269581049776904505142188754558200458916103073191273239880400895 rfl
  have hInt17 : (3371516967066919026984382501649699353360131556509744440626353296078347257866747600951133622844936757592126573190745903174427200452624267795361006834399194370408871 : Int) * 1099511627776 ≤ (1243921840817 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1756138289699201209694281028560709788334153183285699250533889202001029932407800557307726197865149395831839122010861025938384731440875977690872926808726760119599104 rfl
  have hBridge18 : (rup q11EdgeS004G037082F00AtanPositive.hi) = N3.frac (1243921840817) 1099511627776 := root129_rup_cert (1243921840817 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082F00AtanValue.lo = N3.frac (1243921840815) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G037082F00AtanValue.hi = N3.frac (1243921840817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1243921840815 : Int) * 1099511627776 = (1243921840815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082F00AtanPositive.lo) = q11EdgeS004G037082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1243921840817 : Int) * 1099511627776 = (1243921840817 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082F00AtanPositive.hi) = q11EdgeS004G037082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082F00 : EV := ⟨⟨((998846445227 : Rat) / 1099511627776), ((998846445383 : Rat) / 1099511627776)⟩, ⟨((485535868871 : Rat) / 549755813888), ((242767934453 : Rat) / 274877906944)⟩, ⟨((1243921840815 : Rat) / 1099511627776), ((1243921840817 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G037082F00AtU_exact : edge q11EdgeS004G037082F00U q11EdgeS004G037082Y = q11EdgeS004G037082F00 := by
  refine q11Edge082_exact q11EdgeS004G037082F00U q11EdgeS004G037082Y q11EdgeS004G037082F00LogArgument q11EdgeS004G037082F00AtanArgument q11EdgeS004G037082F00LogValue q11EdgeS004G037082F00AtanValue q11EdgeS004G037082F00
    q11EdgeS004G037082F00LogArgument_exact q11EdgeS004G037082F00AtanArgument_exact q11EdgeS004G037082F00LogValue_exact q11EdgeS004G037082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082F00U = N3.frac (15214503208073034844221) (6951124093976657645000) := rfl
  have hBridge5 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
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
  have hInt17 : 0 < (6951124093976657645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6951124093976657644999 rfl
  have hInt18 : (0 : Int) * 6951124093976657645000 ≤ (15214503208073034844221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15214503208073034844221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082F00LogValue.lo = N3.frac (485535868871) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G037082F00LogValue.hi = N3.frac (242767934453) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (485535868871 : Int) * (549755813888 : Int) = (485535868871 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.lo) = N3.frac (485535868871) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (242767934453 : Int) * (274877906944 : Int) = (242767934453 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.hi) = N3.frac (242767934453) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082F00AtanValue.lo = N3.frac (1243921840815) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G037082F00AtanValue.hi = N3.frac (1243921840817) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((485535868871 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-64219945017 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.lo) - (1 : Rat)) = N3.frac (-64219945017) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15214503208073034844221 : Int) * (-64219945017 : Int) * (3821420883720624022100912373760000 : Int) = (-977074559483420408216197780196757 : Int) * 6951124093976657645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.lo) - (1 : Rat))) = N3.frac (-977074559483420408216197780196757) (3821420883720624022100912373760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (1243921840815 : Int) * (11941940261626950069065351168 : Int) = (13901960485262726618269921875 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082F00AtanValue.lo) = N3.frac (13901960485262726618269921875) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3821420883720624022100912373760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-977074559483420408216197780196757 : Int) * 11941940261626950069065351168 + (13901960485262726618269921875 : Int) * 3821420883720624022100912373760000) * (3821420883720624022100912373760000 : Int) = (3471552795800652109630177219803243 : Int) * 3821420883720624022100912373760000 * 11941940261626950069065351168 := rfl
  have hBridge57 : ((q11EdgeS004G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F00AtanValue.lo)) = N3.frac (3471552795800652109630177219803243) (3821420883720624022100912373760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((242767934453 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-32109972491 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.hi) - (1 : Rat)) = N3.frac (-32109972491) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1910710441860312011050456186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15214503208073034844221 : Int) * (-32109972491 : Int) * (1910710441860312011050456186880000 : Int) = (-488537279475456397966820780324511 : Int) * 6951124093976657645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.hi) - (1 : Rat))) = N3.frac (-488537279475456397966820780324511) (1910710441860312011050456186880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (1243921840817 : Int) * (11941940261626950069065351168 : Int) = (13901960485285078441397578125 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082F00AtanValue.hi) = N3.frac (13901960485285078441397578125) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1910710441860312011050456186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1910710441860312011050456186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-488537279475456397966820780324511 : Int) * 11941940261626950069065351168 + (13901960485285078441397578125 : Int) * 1910710441860312011050456186880000) * (1910710441860312011050456186880000 : Int) = (1735776398170156152656791719675489 : Int) * 1910710441860312011050456186880000 * 11941940261626950069065351168 := rfl
  have hBridge77 : ((q11EdgeS004G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F00AtanValue.hi)) = N3.frac (1735776398170156152656791719675489) (1910710441860312011050456186880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3821420883720624022100912373760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (998846445227 : Int) * 3821420883720624022100912373760000 ≤ (3471552795800652109630177219803243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532520000085151513623461330157568 rfl
  have hInt80 : (3471552795800652109630177219803243 : Int) * 1099511627776 < ((998846445227 : Int)+1) * 3821420883720624022100912373760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3288900883635472508477451043602431 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F00AtanValue.lo))) = N3.frac (998846445227) 1099511627776 := root129_rdn_cert (998846445227 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1910710441860312011050456186880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((998846445383 : Int)-1) * 1910710441860312011050456186880000 < (1735776398170156152656791719675489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 787471612582544647577291890622463 rfl
  have hInt84 : (1735776398170156152656791719675489 : Int) * 1099511627776 ≤ (998846445383 : Int) * 1910710441860312011050456186880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1123238829277767363473164296257536 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F00AtanValue.hi))) = N3.frac (998846445383) 1099511627776 := root129_rup_cert (998846445383 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082F00.g.lo = N3.frac (998846445227) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (998846445227 : Int) * 1099511627776 = (998846445227 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F00AtanValue.lo))) = q11EdgeS004G037082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082F00.g.hi = N3.frac (998846445383) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (998846445383 : Int) * 1099511627776 = (998846445383 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082F00AtanValue.hi))) = q11EdgeS004G037082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082F00.l.lo = N3.frac (485535868871) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (485535868871 : Int) * 549755813888 = (485535868871 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.lo) = q11EdgeS004G037082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082F00.l.hi = N3.frac (242767934453) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (242767934453 : Int) * 274877906944 = (242767934453 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082F00LogValue.hi) = q11EdgeS004G037082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082F00.a.lo = N3.frac (1243921840815) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1243921840815 : Int) * 1099511627776 = (1243921840815 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G037082F00AtanValue.lo = q11EdgeS004G037082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082F00.a.hi = N3.frac (1243921840817) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1243921840817 : Int) * 1099511627776 = (1243921840817 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G037082F00AtanValue.hi = q11EdgeS004G037082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082F00_exact : edge (q11EdgeS004G037082X + frequencyEdge 0) q11EdgeS004G037082Y = q11EdgeS004G037082F00 := by
  rw [q11EdgeS004G037082F00U_exact]
  exact q11EdgeS004G037082F00AtU_exact

end Li2Lean.P0.Q11Data
end
