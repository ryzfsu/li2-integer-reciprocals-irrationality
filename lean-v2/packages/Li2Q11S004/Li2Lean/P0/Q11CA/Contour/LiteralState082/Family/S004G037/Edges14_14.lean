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
def q11EdgeS004G037082E0U : Rat := ((11738941161084706021721 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082E0LogArgument : Rat := ((188962188889523697711660089026277798523801841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082E0AtanArgument : Rat := ((249764705554993745143 : Rat) / 152182625550000000000)
theorem q11EdgeS004G037082E0U_exact : q11EdgeS004G037082X = q11EdgeS004G037082E0U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082E0U = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11738941161084706021721 : Int) * 6951124093976657645000 = (11738941161084706021721 : Int) * 6951124093976657645000 := rfl
  have hBridge6 : q11EdgeS004G037082X = q11EdgeS004G037082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G037082E0LogArgument_exact : q11EdgeS004G037082E0U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082E0LogArgument := by
  have hBridge1 : q11EdgeS004G037082E0U = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11738941161084706021721 : Int) * (11738941161084706021721 : Int) * (48318126169862809623498142125536946025000000 : Int) = (137802739583408745930937589026277798523801841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082E0U * q11EdgeS004G037082E0U) = N3.frac (137802739583408745930937589026277798523801841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0U ^ 2) = (q11EdgeS004G037082E0U * q11EdgeS004G037082E0U) := pow_two q11EdgeS004G037082E0U
  have hBridge8 : (q11EdgeS004G037082E0U ^ 2) = N3.frac (137802739583408745930937589026277798523801841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((137802739583408745930937589026277798523801841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (188962188889523697711660089026277798523801841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082E0U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (188962188889523697711660089026277798523801841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082E0LogArgument = N3.frac (188962188889523697711660089026277798523801841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188962188889523697711660089026277798523801841 : Int) * 48318126169862809623498142125536946025000000 = (188962188889523697711660089026277798523801841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082E0U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082E0AtanArgument_exact : q11EdgeS004G037082E0U / q11EdgeS004G037082Y = q11EdgeS004G037082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G037082E0U = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152182625550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11738941161084706021721 : Int) * 1390224818795331529 * (152182625550000000000 : Int) = (249764705554993745143 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082E0U / q11EdgeS004G037082Y) = N3.frac (249764705554993745143) (152182625550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082E0AtanArgument = N3.frac (249764705554993745143) (152182625550000000000) := rfl
  have hInt10 : (152182625550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (152182625550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249764705554993745143 : Int) * 152182625550000000000 = (249764705554993745143 : Int) * 152182625550000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082E0U / q11EdgeS004G037082Y) = q11EdgeS004G037082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082E0LogK : Int := 2
def q11EdgeS004G037082E0LogDown : Rat := ((1074990590299 : Rat) / 1099511627776)
def q11EdgeS004G037082E0LogUp : Rat := ((268747647575 : Rat) / 274877906944)
def q11EdgeS004G037082E0LogY : Rat := ((-24521037477 : Rat) / 2174502218075)
theorem q11EdgeS004G037082E0LogK_exact : logRed q11EdgeS004G037082E0LogArgument = q11EdgeS004G037082E0LogK := by
  have hBridge1 : q11EdgeS004G037082E0LogArgument = N3.frac (188962188889523697711660089026277798523801841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9495319580791794217456481559052552484960239 : Int) * 188962188889523697711660089026277798523801841 + (37134229210053541509732868881980759516808800 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082E0LogArgument.num = (188962188889523697711660089026277798523801841 : Int) ∧ q11EdgeS004G037082E0LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (-9495319580791794217456481559052552484960239) (37134229210053541509732868881980759516808800) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 188962188889523697711660089026277798523801841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (188962188889523697711660089026277798523801841 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 188962188889523697711660089026277798523801841 = 147 := N3.log2 hInt5 hInt6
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
  have hInt21 : (188962188889523697711660089026277798523801841 : Int) * 1 * (193272504679451238493992568502147784100000000 : Int) = (188962188889523697711660089026277798523801841 : Int) * 48318126169862809623498142125536946025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082E0LogArgument / pow2z (2 : Int)) = N3.frac (188962188889523697711660089026277798523801841) (193272504679451238493992568502147784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (193272504679451238493992568502147784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193272504679451238493992568502147784099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (188962188889523697711660089026277798523801841 : Int) * 3 ≤ (4 : Int) * 193272504679451238493992568502147784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206203452049233860840990006929757740828594477 rfl
  have hBridge42 : (q11EdgeS004G037082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (193272504679451238493992568502147784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193272504679451238493992568502147784099999999 rfl
  have hInt45 : (2 : Int) * 193272504679451238493992568502147784100000000 ≤ (188962188889523697711660089026277798523801841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180341557309668616146995130074537827371405523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G037082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 145 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G037082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 188962188889523697711660089026277798523801841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G037082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G037082E0LogDown_exact : rdn (q11EdgeS004G037082E0LogArgument / pow2z q11EdgeS004G037082E0LogK) = q11EdgeS004G037082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G037082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G037082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E0LogArgument = N3.frac (188962188889523697711660089026277798523801841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193272504679451238493992568502147784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188962188889523697711660089026277798523801841 : Int) * 1 * (193272504679451238493992568502147784100000000 : Int) = (188962188889523697711660089026277798523801841 : Int) * 48318126169862809623498142125536946025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E0LogArgument / pow2z q11EdgeS004G037082E0LogK) = N3.frac (188962188889523697711660089026277798523801841) (193272504679451238493992568502147784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (193272504679451238493992568502147784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1074990590299 : Int) * 193272504679451238493992568502147784100000000 ≤ (188962188889523697711660089026277798523801841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106656060230247801052736414281325632075535616 rfl
  have hInt18 : (188962188889523697711660089026277798523801841 : Int) * 1099511627776 < ((1074990590299 : Int)+1) * 193272504679451238493992568502147784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86616444449203437441256154220822152024464383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082E0LogArgument / pow2z q11EdgeS004G037082E0LogK)) = N3.frac (1074990590299) 1099511627776 := root129_rdn_cert (1074990590299 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082E0LogDown = N3.frac (1074990590299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1074990590299 : Int) * 1099511627776 = (1074990590299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082E0LogArgument / pow2z q11EdgeS004G037082E0LogK)) = q11EdgeS004G037082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082E0LogUp_exact : rup (q11EdgeS004G037082E0LogArgument / pow2z q11EdgeS004G037082E0LogK) = q11EdgeS004G037082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G037082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G037082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E0LogArgument = N3.frac (188962188889523697711660089026277798523801841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193272504679451238493992568502147784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188962188889523697711660089026277798523801841 : Int) * 1 * (193272504679451238493992568502147784100000000 : Int) = (188962188889523697711660089026277798523801841 : Int) * 48318126169862809623498142125536946025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E0LogArgument / pow2z q11EdgeS004G037082E0LogK) = N3.frac (188962188889523697711660089026277798523801841) (193272504679451238493992568502147784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (193272504679451238493992568502147784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1074990590300 : Int)-1) * 193272504679451238493992568502147784100000000 < (188962188889523697711660089026277798523801841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106656060230247801052736414281325632075535615 rfl
  have hInt18 : (188962188889523697711660089026277798523801841 : Int) * 1099511627776 ≤ (1074990590300 : Int) * 193272504679451238493992568502147784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86616444449203437441256154220822152024464384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082E0LogArgument / pow2z q11EdgeS004G037082E0LogK)) = N3.frac (1074990590300) 1099511627776 := root129_rup_cert (1074990590300 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082E0LogUp = N3.frac (268747647575) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1074990590300 : Int) * 274877906944 = (268747647575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082E0LogArgument / pow2z q11EdgeS004G037082E0LogK)) = q11EdgeS004G037082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082E0LogY_exact : logCoordinate q11EdgeS004G037082E0LogDown = q11EdgeS004G037082E0LogY := by
  have hBridge1 : q11EdgeS004G037082E0LogDown = N3.frac (1074990590299) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1074990590299 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-24521037477 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082E0LogDown - (1 : Rat)) = N3.frac (-24521037477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1074990590299 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2174502218075 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082E0LogDown + (1 : Rat)) = N3.frac (2174502218075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-24521037477 : Int) * 1099511627776 * (2174502218075 : Int) = (-24521037477 : Int) * 1099511627776 * (2174502218075 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082E0LogDown - (1 : Rat)) / (q11EdgeS004G037082E0LogDown + (1 : Rat))) = N3.frac (-24521037477) (2174502218075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082E0LogDown = ((q11EdgeS004G037082E0LogDown - (1 : Rat)) / (q11EdgeS004G037082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082E0LogDown = N3.frac (-24521037477) (2174502218075) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt23 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-24521037477 : Int) * 2174502218075 = (-24521037477 : Int) * 2174502218075 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082E0LogDown = q11EdgeS004G037082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082E0LogH0 : Rat := ((182015211552459123299436229313794313349461210051902038102056333026620752949171576950845845591619532541290995996024752782868668 : Rat) / 182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125)
def q11EdgeS004G037082E0LogH1 : Rat := ((38494856268546775802095134086937877415250929511497185561921902132133881486872614411044639485923405901 : Rat) / 115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375)
def q11EdgeS004G037082E0LogH2 : Rat := ((1628243300655271724651789290478865598938233603068578727952024675479601786848 : Rat) / 8140477029551022108102360272231593056095314138519817641048501720618408203125)
def q11EdgeS004G037082E0LogH3 : Rat := ((245965990037061174547671560953908829969397825138887 : Rat) / 1721591640382994052174307678246731345606148811328125)
def q11EdgeS004G037082E0LogH4 : Rat := ((52018470392054579370491636 : Rat) / 468117529744896390813856875)
def q11EdgeS004G037082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082E0LogP1 : Rat := ((601281278948438525529 : Rat) / 4728459896413094856705625)
def q11EdgeS004G037082E0LogP2 : Rat := ((361539176413869942368561128831623584729841 : Rat) / 22358332991986935742523476340866640852027906640625)
def q11EdgeS004G037082E0LogP3 : Rat := ((217386738384096859272094604569811598755668964425109797846610889 : Rat) / 105720480903260027377952730808202507222017066734023605727902619748291015625)
def q11EdgeS004G037082E0LogP4 : Rat := ((130710576082019372041482486842986177292620262743615398288909335120207032872955885281 : Rat) / 499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625)
def q11EdgeS004G037082E0LogP5 : Rat := ((78593822358683786892136685691407050463479243677917796193097578759001607705411820570623381733774513838649 : Rat) / 2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625)
def q11EdgeS004G037082E0LogP6 : Rat := ((47256994025275770773941798332349720462378306812068982811109696533168737650572101437272388321295347028684368038309063373370321 : Rat) / 11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625)
theorem q11EdgeS004G037082E0LogH6_exact : hsum (q11EdgeS004G037082E0LogY ^ 2) 6 0 = q11EdgeS004G037082E0LogH6 := by
  have hBridge1 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt2 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge6 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge8 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082E0LogH5_exact : hsum (q11EdgeS004G037082E0LogY ^ 2) 5 1 = q11EdgeS004G037082E0LogH5 := by
  have hBridge1 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt2 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge6 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge8 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601281278948438525529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4728459896413094856705625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH6)) = q11EdgeS004G037082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 5 0 q11EdgeS004G037082E0LogH6 q11EdgeS004G037082E0LogH5 q11EdgeS004G037082E0LogH6_exact hBridge32
theorem q11EdgeS004G037082E0LogH4_exact : hsum (q11EdgeS004G037082E0LogY ^ 2) 4 2 = q11EdgeS004G037082E0LogH4 := by
  have hBridge1 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt2 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge6 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge8 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E0LogH4 = N3.frac (52018470392054579370491636) (468117529744896390813856875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52013058860544043423761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601281278948438525529 : Int) * (1 : Int) * (52013058860544043423761875 : Int) = (601281278948438525529 : Int) * 4728459896413094856705625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH5) = N3.frac (601281278948438525529) (52013058860544043423761875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52013058860544043423761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (468117529744896390813856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52013058860544043423761875 + (601281278948438525529 : Int) * 9) * (468117529744896390813856875 : Int) = (52018470392054579370491636 : Int) * 9 * 52013058860544043423761875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH5)) = N3.frac (52018470392054579370491636) (468117529744896390813856875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (468117529744896390813856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (468117529744896390813856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52018470392054579370491636 : Int) * 468117529744896390813856875 = (52018470392054579370491636 : Int) * 468117529744896390813856875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH5)) = q11EdgeS004G037082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 4 1 q11EdgeS004G037082E0LogH5 q11EdgeS004G037082E0LogH4 q11EdgeS004G037082E0LogH5_exact hBridge32
theorem q11EdgeS004G037082E0LogH3_exact : hsum (q11EdgeS004G037082E0LogY ^ 2) 3 3 = q11EdgeS004G037082E0LogH3 := by
  have hBridge1 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt2 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge6 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge8 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E0LogH3 = N3.frac (245965990037061174547671560953908829969397825138887) (1721591640382994052174307678246731345606148811328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E0LogH4 = N3.frac (52018470392054579370491636) (468117529744896390813856875) := rfl
  have hInt19 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (468117529744896390813856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245941662911856293167758239749533049372306973046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601281278948438525529 : Int) * (52018470392054579370491636 : Int) * (245941662911856293167758239749533049372306973046875 : Int) = (3475303600697339987617314910825799584407441716 : Int) * 4728459896413094856705625 * 468117529744896390813856875 := rfl
  have hBridge23 : ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH4) = N3.frac (3475303600697339987617314910825799584407441716) (245941662911856293167758239749533049372306973046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245941662911856293167758239749533049372306973046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1721591640382994052174307678246731345606148811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 245941662911856293167758239749533049372306973046875 + (3475303600697339987617314910825799584407441716 : Int) * 7) * (1721591640382994052174307678246731345606148811328125 : Int) = (245965990037061174547671560953908829969397825138887 : Int) * 7 * 245941662911856293167758239749533049372306973046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH4)) = N3.frac (245965990037061174547671560953908829969397825138887) (1721591640382994052174307678246731345606148811328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1721591640382994052174307678246731345606148811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1721591640382994052174307678246731345606148811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (245965990037061174547671560953908829969397825138887 : Int) * 1721591640382994052174307678246731345606148811328125 = (245965990037061174547671560953908829969397825138887 : Int) * 1721591640382994052174307678246731345606148811328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH4)) = q11EdgeS004G037082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 3 2 q11EdgeS004G037082E0LogH4 q11EdgeS004G037082E0LogH3 q11EdgeS004G037082E0LogH4_exact hBridge32
theorem q11EdgeS004G037082E0LogH2_exact : hsum (q11EdgeS004G037082E0LogY ^ 2) 2 4 = q11EdgeS004G037082E0LogH2 := by
  have hBridge1 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt2 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge6 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge8 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E0LogH2 = N3.frac (1628243300655271724651789290478865598938233603068578727952024675479601786848) (8140477029551022108102360272231593056095314138519817641048501720618408203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E0LogH3 = N3.frac (245965990037061174547671560953908829969397825138887) (1721591640382994052174307678246731345606148811328125) := rfl
  have hInt19 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1721591640382994052174307678246731345606148811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8140477029551022108102360272231593056095314138519817641048501720618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601281278948438525529 : Int) * (245965990037061174547671560953908829969397825138887 : Int) * (8140477029551022108102360272231593056095314138519817641048501720618408203125 : Int) = (147894745067303031317236032546987719170775364615199742324331355920146223 : Int) * 4728459896413094856705625 * 1721591640382994052174307678246731345606148811328125 := rfl
  have hBridge23 : ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH3) = N3.frac (147894745067303031317236032546987719170775364615199742324331355920146223) (8140477029551022108102360272231593056095314138519817641048501720618408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8140477029551022108102360272231593056095314138519817641048501720618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8140477029551022108102360272231593056095314138519817641048501720618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8140477029551022108102360272231593056095314138519817641048501720618408203125 + (147894745067303031317236032546987719170775364615199742324331355920146223 : Int) * 5) * (8140477029551022108102360272231593056095314138519817641048501720618408203125 : Int) = (1628243300655271724651789290478865598938233603068578727952024675479601786848 : Int) * 5 * 8140477029551022108102360272231593056095314138519817641048501720618408203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH3)) = N3.frac (1628243300655271724651789290478865598938233603068578727952024675479601786848) (8140477029551022108102360272231593056095314138519817641048501720618408203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8140477029551022108102360272231593056095314138519817641048501720618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8140477029551022108102360272231593056095314138519817641048501720618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1628243300655271724651789290478865598938233603068578727952024675479601786848 : Int) * 8140477029551022108102360272231593056095314138519817641048501720618408203125 = (1628243300655271724651789290478865598938233603068578727952024675479601786848 : Int) * 8140477029551022108102360272231593056095314138519817641048501720618408203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH3)) = q11EdgeS004G037082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 2 3 q11EdgeS004G037082E0LogH3 q11EdgeS004G037082E0LogH2 q11EdgeS004G037082E0LogH3_exact hBridge32
theorem q11EdgeS004G037082E0LogH1_exact : hsum (q11EdgeS004G037082E0LogY ^ 2) 1 5 = q11EdgeS004G037082E0LogH1 := by
  have hBridge1 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt2 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge6 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge8 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E0LogH1 = N3.frac (38494856268546775802095134086937877415250929511497185561921902132133881486872614411044639485923405901) (115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E0LogH2 = N3.frac (1628243300655271724651789290478865598938233603068578727952024675479601786848) (8140477029551022108102360272231593056095314138519817641048501720618408203125) := rfl
  have hInt19 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8140477029551022108102360272231593056095314138519817641048501720618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38491919171904004116009198536567031114886129956764458083465027937399376338093446969230504913330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601281278948438525529 : Int) * (1628243300655271724651789290478865598938233603068578727952024675479601786848 : Int) * (38491919171904004116009198536567031114886129956764458083465027937399376338093446969230504913330078125 : Int) = (979032214257228695311850123615433454933184910909159485624731578168382926389147271378190864442592 : Int) * 4728459896413094856705625 * 8140477029551022108102360272231593056095314138519817641048501720618408203125 := rfl
  have hBridge23 : ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH2) = N3.frac (979032214257228695311850123615433454933184910909159485624731578168382926389147271378190864442592) (38491919171904004116009198536567031114886129956764458083465027937399376338093446969230504913330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38491919171904004116009198536567031114886129956764458083465027937399376338093446969230504913330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38491919171904004116009198536567031114886129956764458083465027937399376338093446969230504913330078125 + (979032214257228695311850123615433454933184910909159485624731578168382926389147271378190864442592 : Int) * 3) * (115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375 : Int) = (38494856268546775802095134086937877415250929511497185561921902132133881486872614411044639485923405901 : Int) * 3 * 38491919171904004116009198536567031114886129956764458083465027937399376338093446969230504913330078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH2)) = N3.frac (38494856268546775802095134086937877415250929511497185561921902132133881486872614411044639485923405901) (115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38494856268546775802095134086937877415250929511497185561921902132133881486872614411044639485923405901 : Int) * 115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375 = (38494856268546775802095134086937877415250929511497185561921902132133881486872614411044639485923405901 : Int) * 115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH2)) = q11EdgeS004G037082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 1 4 q11EdgeS004G037082E0LogH2 q11EdgeS004G037082E0LogH1 q11EdgeS004G037082E0LogH2_exact hBridge32
theorem q11EdgeS004G037082E0LogH0_exact : hsum (q11EdgeS004G037082E0LogY ^ 2) 0 6 = q11EdgeS004G037082E0LogH0 := by
  have hBridge1 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt2 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge6 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge8 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082E0LogH0 = N3.frac (182015211552459123299436229313794313349461210051902038102056333026620752949171576950845845591619532541290995996024752782868668) (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082E0LogH1 = N3.frac (38494856268546775802095134086937877415250929511497185561921902132133881486872614411044639485923405901) (115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375) := rfl
  have hInt19 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601281278948438525529 : Int) * (38494856268546775802095134086937877415250929511497185561921902132133881486872614411044639485923405901 : Int) * (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 : Int) = (7715412136696040425618174734227138440416774580567494890502217459260967104393135234702410242201941038964863040591405915543 : Int) * 4728459896413094856705625 * 115475757515712012348027595609701093344658389870293374250395083812198129014280340907691514739990234375 := rfl
  have hBridge23 : ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH1) = N3.frac (7715412136696040425618174734227138440416774580567494890502217459260967104393135234702410242201941038964863040591405915543) (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 + (7715412136696040425618174734227138440416774580567494890502217459260967104393135234702410242201941038964863040591405915543 : Int) * 1) * (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 : Int) = (182015211552459123299436229313794313349461210051902038102056333026620752949171576950845845591619532541290995996024752782868668 : Int) * 1 * 182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH1)) = N3.frac (182015211552459123299436229313794313349461210051902038102056333026620752949171576950845845591619532541290995996024752782868668) (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182015211552459123299436229313794313349461210051902038102056333026620752949171576950845845591619532541290995996024752782868668 : Int) * 182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 = (182015211552459123299436229313794313349461210051902038102056333026620752949171576950845845591619532541290995996024752782868668 : Int) * 182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082E0LogY ^ 2) * q11EdgeS004G037082E0LogH1)) = q11EdgeS004G037082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 0 5 q11EdgeS004G037082E0LogH1 q11EdgeS004G037082E0LogH0 q11EdgeS004G037082E0LogH1_exact hBridge32
theorem q11EdgeS004G037082E0LogP0_exact : (q11EdgeS004G037082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082E0LogP0 := by
  have hBridge1 : q11EdgeS004G037082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082E0LogP1_exact : (q11EdgeS004G037082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082E0LogP1 := by
  have hBridge1 : q11EdgeS004G037082E0LogP1 = N3.frac (601281278948438525529) (4728459896413094856705625) := rfl
  have hBridge2 : q11EdgeS004G037082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt4 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge8 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge10 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (601281278948438525529 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 1 * 4728459896413094856705625 := rfl
  have hBridge15 : (q11EdgeS004G037082E0LogP0 * (q11EdgeS004G037082E0LogY ^ 2)) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (601281278948438525529 : Int) * 4728459896413094856705625 = (601281278948438525529 : Int) * 4728459896413094856705625 := rfl
  have hBridge19 : (q11EdgeS004G037082E0LogP0 * (q11EdgeS004G037082E0LogY ^ 2)) = q11EdgeS004G037082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 0 q11EdgeS004G037082E0LogP0 q11EdgeS004G037082E0LogP1 q11EdgeS004G037082E0LogP0_exact hBridge19
theorem q11EdgeS004G037082E0LogP2_exact : (q11EdgeS004G037082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082E0LogP2 := by
  have hBridge1 : q11EdgeS004G037082E0LogP2 = N3.frac (361539176413869942368561128831623584729841) (22358332991986935742523476340866640852027906640625) := rfl
  have hBridge2 : q11EdgeS004G037082E0LogP1 = N3.frac (601281278948438525529) (4728459896413094856705625) := rfl
  have hBridge3 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt4 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge8 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge10 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge9.trans hBridge8
  have hInt11 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22358332991986935742523476340866640852027906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601281278948438525529 : Int) * (601281278948438525529 : Int) * (22358332991986935742523476340866640852027906640625 : Int) = (361539176413869942368561128831623584729841 : Int) * 4728459896413094856705625 * 4728459896413094856705625 := rfl
  have hBridge15 : (q11EdgeS004G037082E0LogP1 * (q11EdgeS004G037082E0LogY ^ 2)) = N3.frac (361539176413869942368561128831623584729841) (22358332991986935742523476340866640852027906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22358332991986935742523476340866640852027906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22358332991986935742523476340866640852027906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (361539176413869942368561128831623584729841 : Int) * 22358332991986935742523476340866640852027906640625 = (361539176413869942368561128831623584729841 : Int) * 22358332991986935742523476340866640852027906640625 := rfl
  have hBridge19 : (q11EdgeS004G037082E0LogP1 * (q11EdgeS004G037082E0LogY ^ 2)) = q11EdgeS004G037082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 1 q11EdgeS004G037082E0LogP1 q11EdgeS004G037082E0LogP2 q11EdgeS004G037082E0LogP1_exact hBridge19
theorem q11EdgeS004G037082E0LogP3_exact : (q11EdgeS004G037082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082E0LogP3 := by
  have hBridge1 : q11EdgeS004G037082E0LogP3 = N3.frac (217386738384096859272094604569811598755668964425109797846610889) (105720480903260027377952730808202507222017066734023605727902619748291015625) := rfl
  have hBridge2 : q11EdgeS004G037082E0LogP2 = N3.frac (361539176413869942368561128831623584729841) (22358332991986935742523476340866640852027906640625) := rfl
  have hBridge3 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt4 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge8 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge10 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge9.trans hBridge8
  have hInt11 : (22358332991986935742523476340866640852027906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105720480903260027377952730808202507222017066734023605727902619748291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (361539176413869942368561128831623584729841 : Int) * (601281278948438525529 : Int) * (105720480903260027377952730808202507222017066734023605727902619748291015625 : Int) = (217386738384096859272094604569811598755668964425109797846610889 : Int) * 22358332991986935742523476340866640852027906640625 * 4728459896413094856705625 := rfl
  have hBridge15 : (q11EdgeS004G037082E0LogP2 * (q11EdgeS004G037082E0LogY ^ 2)) = N3.frac (217386738384096859272094604569811598755668964425109797846610889) (105720480903260027377952730808202507222017066734023605727902619748291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105720480903260027377952730808202507222017066734023605727902619748291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105720480903260027377952730808202507222017066734023605727902619748291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217386738384096859272094604569811598755668964425109797846610889 : Int) * 105720480903260027377952730808202507222017066734023605727902619748291015625 = (217386738384096859272094604569811598755668964425109797846610889 : Int) * 105720480903260027377952730808202507222017066734023605727902619748291015625 := rfl
  have hBridge19 : (q11EdgeS004G037082E0LogP2 * (q11EdgeS004G037082E0LogY ^ 2)) = q11EdgeS004G037082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 2 q11EdgeS004G037082E0LogP2 q11EdgeS004G037082E0LogP3 q11EdgeS004G037082E0LogP2_exact hBridge19
theorem q11EdgeS004G037082E0LogP4_exact : (q11EdgeS004G037082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082E0LogP4 := by
  have hBridge1 : q11EdgeS004G037082E0LogP4 = N3.frac (130710576082019372041482486842986177292620262743615398288909335120207032872955885281) (499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625) := rfl
  have hBridge2 : q11EdgeS004G037082E0LogP3 = N3.frac (217386738384096859272094604569811598755668964425109797846610889) (105720480903260027377952730808202507222017066734023605727902619748291015625) := rfl
  have hBridge3 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt4 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge8 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge10 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge9.trans hBridge8
  have hInt11 : (105720480903260027377952730808202507222017066734023605727902619748291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217386738384096859272094604569811598755668964425109797846610889 : Int) * (601281278948438525529 : Int) * (499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625 : Int) = (130710576082019372041482486842986177292620262743615398288909335120207032872955885281 : Int) * 105720480903260027377952730808202507222017066734023605727902619748291015625 * 4728459896413094856705625 := rfl
  have hBridge15 : (q11EdgeS004G037082E0LogP3 * (q11EdgeS004G037082E0LogY ^ 2)) = N3.frac (130710576082019372041482486842986177292620262743615398288909335120207032872955885281) (499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130710576082019372041482486842986177292620262743615398288909335120207032872955885281 : Int) * 499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625 = (130710576082019372041482486842986177292620262743615398288909335120207032872955885281 : Int) * 499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625 := rfl
  have hBridge19 : (q11EdgeS004G037082E0LogP3 * (q11EdgeS004G037082E0LogY ^ 2)) = q11EdgeS004G037082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 3 q11EdgeS004G037082E0LogP3 q11EdgeS004G037082E0LogP4 q11EdgeS004G037082E0LogP3_exact hBridge19
theorem q11EdgeS004G037082E0LogP5_exact : (q11EdgeS004G037082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082E0LogP5 := by
  have hBridge1 : q11EdgeS004G037082E0LogP5 = N3.frac (78593822358683786892136685691407050463479243677917796193097578759001607705411820570623381733774513838649) (2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625) := rfl
  have hBridge2 : q11EdgeS004G037082E0LogP4 = N3.frac (130710576082019372041482486842986177292620262743615398288909335120207032872955885281) (499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625) := rfl
  have hBridge3 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt4 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge8 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge10 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge9.trans hBridge8
  have hInt11 : (499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130710576082019372041482486842986177292620262743615398288909335120207032872955885281 : Int) * (601281278948438525529 : Int) * (2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625 : Int) = (78593822358683786892136685691407050463479243677917796193097578759001607705411820570623381733774513838649 : Int) * 499895054180571482026093487487883520972547142295642312772273090096095796598616194405590972900390625 * 4728459896413094856705625 := rfl
  have hBridge15 : (q11EdgeS004G037082E0LogP4 * (q11EdgeS004G037082E0LogY ^ 2)) = N3.frac (78593822358683786892136685691407050463479243677917796193097578759001607705411820570623381733774513838649) (2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78593822358683786892136685691407050463479243677917796193097578759001607705411820570623381733774513838649 : Int) * 2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625 = (78593822358683786892136685691407050463479243677917796193097578759001607705411820570623381733774513838649 : Int) * 2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625 := rfl
  have hBridge19 : (q11EdgeS004G037082E0LogP4 * (q11EdgeS004G037082E0LogY ^ 2)) = q11EdgeS004G037082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 4 q11EdgeS004G037082E0LogP4 q11EdgeS004G037082E0LogP5 q11EdgeS004G037082E0LogP4_exact hBridge19
theorem q11EdgeS004G037082E0LogP6_exact : (q11EdgeS004G037082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082E0LogP6 := by
  have hBridge1 : q11EdgeS004G037082E0LogP6 = N3.frac (47256994025275770773941798332349720462378306812068982811109696533168737650572101437272388321295347028684368038309063373370321) (11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625) := rfl
  have hBridge2 : q11EdgeS004G037082E0LogP5 = N3.frac (78593822358683786892136685691407050463479243677917796193097578759001607705411820570623381733774513838649) (2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625) := rfl
  have hBridge3 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hInt4 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge8 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge10 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge9.trans hBridge8
  have hInt11 : (2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78593822358683786892136685691407050463479243677917796193097578759001607705411820570623381733774513838649 : Int) * (601281278948438525529 : Int) * (11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625 : Int) = (47256994025275770773941798332349720462378306812068982811109696533168737650572101437272388321295347028684368038309063373370321 : Int) * 2363733716108083470896241703104676444298971341263915202690465335183915480286586802800144716641264033769506897830963134765625 * 4728459896413094856705625 := rfl
  have hBridge15 : (q11EdgeS004G037082E0LogP5 * (q11EdgeS004G037082E0LogY ^ 2)) = N3.frac (47256994025275770773941798332349720462378306812068982811109696533168737650572101437272388321295347028684368038309063373370321) (11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47256994025275770773941798332349720462378306812068982811109696533168737650572101437272388321295347028684368038309063373370321 : Int) * 11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625 = (47256994025275770773941798332349720462378306812068982811109696533168737650572101437272388321295347028684368038309063373370321 : Int) * 11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625 := rfl
  have hBridge19 : (q11EdgeS004G037082E0LogP5 * (q11EdgeS004G037082E0LogY ^ 2)) = q11EdgeS004G037082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0LogY ^ 2) 5 q11EdgeS004G037082E0LogP5 q11EdgeS004G037082E0LogP6 q11EdgeS004G037082E0LogP5_exact hBridge19
def q11EdgeS004G037082E0LogPositive : QI := ⟨((1499448166463 : Rat) / 1099511627776), ((1499448166465 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082E0LogPositive_exact : logPos q11EdgeS004G037082E0LogArgument q11EdgeS004G037082E0LogK = q11EdgeS004G037082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082E0LogArgument q11EdgeS004G037082E0LogK q11EdgeS004G037082E0LogDown q11EdgeS004G037082E0LogUp q11EdgeS004G037082E0LogY q11EdgeS004G037082E0LogH0 q11EdgeS004G037082E0LogP6 q11EdgeS004G037082E0LogPositive
    q11EdgeS004G037082E0LogDown_exact q11EdgeS004G037082E0LogUp_exact q11EdgeS004G037082E0LogY_exact q11EdgeS004G037082E0LogH0_exact q11EdgeS004G037082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E0LogDown = N3.frac (1074990590299) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082E0LogUp = N3.frac (268747647575) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G037082E0LogY = N3.frac (-24521037477) (2174502218075) := rfl
  have hBridge7 : q11EdgeS004G037082E0LogH0 = N3.frac (182015211552459123299436229313794313349461210051902038102056333026620752949171576950845845591619532541290995996024752782868668) (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125) := rfl
  have hBridge8 : q11EdgeS004G037082E0LogP6 = N3.frac (47256994025275770773941798332349720462378306812068982811109696533168737650572101437272388321295347028684368038309063373370321) (11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1074990590299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074990590298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2174502218075 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2174502218074 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-24521037477 : Int) * 1 < (0 : Int) * 2174502218075 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24521037476 rfl
  have hBridge16 : q11EdgeS004G037082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G037082E0LogY) = N3.frac (24521037477) (2174502218075) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-24521037477) (2174502218075))
  have hInt18 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-24521037477 : Int) * (182015211552459123299436229313794313349461210051902038102056333026620752949171576950845845591619532541290995996024752782868668 : Int) * (395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375 : Int) = (-4463201823861933513936039671975116350711619729440458991433205292910960321732594514514880366601857794570217562781179906008382651597070636 : Int) * 2174502218075 * 182007496140322427259010611139060086211020793277321470607165830809161491982067183815611143181377330600252031132984161376953125 := rfl
  have hBridge22 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogH0) = N3.frac (-4463201823861933513936039671975116350711619729440458991433205292910960321732594514514880366601857794570217562781179906008382651597070636) (395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4463201823861933513936039671975116350711619729440458991433205292910960321732594514514880366601857794570217562781179906008382651597070636 : Int) * (395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375 : Int) = (-8926403647723867027872079343950232701423239458880917982866410585821920643465189029029760733203715589140435125562359812016765303194141272 : Int) * 1 * 395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogH0)) = N3.frac (-8926403647723867027872079343950232701423239458880917982866410585821920643465189029029760733203715589140435125562359812016765303194141272) (395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24304020060240031714163160361012499981544532706244710184012136268885098759538306973490719098086411093196882172529315867461886621781712329018835723400115966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24521037477 : Int) * (47256994025275770773941798332349720462378306812068982811109696533168737650572101437272388321295347028684368038309063373370321 : Int) * (24304020060240031714163160361012499981544532706244710184012136268885098759538306973490719098086411093196882172529315867461886621781712329018835723400115966796875 : Int) = (1158790521544152260407888131924323596928452229890547923420489680647927589494459429834001798683780321676089982671437514687181685040520117 : Int) * 2174502218075 * 11176820082416568134299285295527830813359945441657265891042582200326320887897955184747653570445949793652238959457064092772797905154287815093994140625 := rfl
  have hBridge32 : ((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) = N3.frac (1158790521544152260407888131924323596928452229890547923420489680647927589494459429834001798683780321676089982671437514687181685040520117) (24304020060240031714163160361012499981544532706244710184012136268885098759538306973490719098086411093196882172529315867461886621781712329018835723400115966796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2174502218075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-24521037477 : Int) * (-24521037477 : Int) * (4728459896413094856705625 : Int) = (601281278948438525529 : Int) * 2174502218075 * 2174502218075 := rfl
  have hBridge37 : (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) = N3.frac (601281278948438525529) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G037082E0LogY ^ 2) = (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogY) := pow_two q11EdgeS004G037082E0LogY
  have hBridge39 : (q11EdgeS004G037082E0LogY ^ 2) = N3.frac (601281278948438525529) (4728459896413094856705625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4728459896413094856705625 - (601281278948438525529 : Int) * 1) * (4728459896413094856705625 : Int) = (4727858615134146418180096 : Int) * 1 * 4728459896413094856705625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2)) = N3.frac (4727858615134146418180096) (4728459896413094856705625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24304020060240031714163160361012499981544532706244710184012136268885098759538306973490719098086411093196882172529315867461886621781712329018835723400115966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4728459896413094856705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24300929508012551652444421460462649475550670810632683177769237523281021023274145653930810998238714326407210382931187326584735985092505108480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4727858615134146418180096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1158790521544152260407888131924323596928452229890547923420489680647927589494459429834001798683780321676089982671437514687181685040520117 : Int) * 4728459896413094856705625 * (24300929508012551652444421460462649475550670810632683177769237523281021023274145653930810998238714326407210382931187326584735985092505108480000000000000000000000 : Int) = (1158790521544152260407888131924323596928452229890547923420489680647927589494459429834001798683780321676089982671437514687181685040520117 : Int) * 24304020060240031714163160361012499981544532706244710184012136268885098759538306973490719098086411093196882172529315867461886621781712329018835723400115966796875 * (4727858615134146418180096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) / ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2))) = N3.frac (1158790521544152260407888131924323596928452229890547923420489680647927589494459429834001798683780321676089982671437514687181685040520117) (24300929508012551652444421460462649475550670810632683177769237523281021023274145653930810998238714326407210382931187326584735985092505108480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24300929508012551652444421460462649475550670810632683177769237523281021023274145653930810998238714326407210382931187326584735985092505108480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12150464754006275826222210730231324737775335405316341588884618761640510511637072826965405499119357163203605191465593663292367992546252554240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1158790521544152260407888131924323596928452229890547923420489680647927589494459429834001798683780321676089982671437514687181685040520117 : Int) * (12150464754006275826222210730231324737775335405316341588884618761640510511637072826965405499119357163203605191465593663292367992546252554240000000000000000000000 : Int) = (1158790521544152260407888131924323596928452229890547923420489680647927589494459429834001798683780321676089982671437514687181685040520117 : Int) * 1 * 24300929508012551652444421460462649475550670810632683177769237523281021023274145653930810998238714326407210382931187326584735985092505108480000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) / ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2)))) = N3.frac (1158790521544152260407888131924323596928452229890547923420489680647927589494459429834001798683780321676089982671437514687181685040520117) (12150464754006275826222210730231324737775335405316341588884618761640510511637072826965405499119357163203605191465593663292367992546252554240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G037082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G037082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G037082E0LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G037082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((268747647575 : Int) * 1099511627776 - (1074990590299 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G037082E0LogUp - q11EdgeS004G037082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074990590299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1074990590299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1074990590299 : Int) = (1 : Int) * 1099511627776 * (1074990590299 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G037082E0LogUp - q11EdgeS004G037082E0LogDown) / q11EdgeS004G037082E0LogDown) = N3.frac (1) (1074990590299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12150464754006275826222210730231324737775335405316341588884618761640510511637072826965405499119357163203605191465593663292367992546252554240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8926403647723867027872079343950232701423239458880917982866410585821920643465189029029760733203715589140435125562359812016765303194141272 : Int) * 12150464754006275826222210730231324737775335405316341588884618761640510511637072826965405499119357163203605191465593663292367992546252554240000000000000000000000 - (1158790521544152260407888131924323596928452229890547923420489680647927589494459429834001798683780321676089982671437514687181685040520117 : Int) * 395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375) * (187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000 : Int) = (-4220277438805615494541153410423679677058105194034085487419796183348869967208104547997795399085743254600807698909661229294018908977932040580466948024831200262013 : Int) * 395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375 * 12150464754006275826222210730231324737775335405316341588884618761640510511637072826965405499119357163203605191465593663292367992546252554240000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) / ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2))))) = N3.frac (-4220277438805615494541153410423679677058105194034085487419796183348869967208104547997795399085743254600807698909661229294018908977932040580466948024831200262013) (187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G037082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4220277438805615494541153410423679677058105194034085487419796183348869967208104547997795399085743254600807698909661229294018908977932040580466948024831200262013 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000) * (187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000 : Int) = (255179182472553522260166010319678659578005286371646663674577734419679929128046471318727948080205215706355718840597302002482160931594160991673433696501664758302851 : Int) * 187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) / ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2))))) + ((q11EdgeS004G037082E0LogK : Rat) * L2.lo)) = N3.frac (255179182472553522260166010319678659578005286371646663674577734419679929128046471318727948080205215706355718840597302002482160931594160991673433696501664758302851) (187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12150464754006275826222210730231324737775335405316341588884618761640510511637072826965405499119357163203605191465593663292367992546252554240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8926403647723867027872079343950232701423239458880917982866410585821920643465189029029760733203715589140435125562359812016765303194141272 : Int) * 12150464754006275826222210730231324737775335405316341588884618761640510511637072826965405499119357163203605191465593663292367992546252554240000000000000000000000 + (1158790521544152260407888131924323596928452229890547923420489680647927589494459429834001798683780321676089982671437514687181685040520117 : Int) * 395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375) * (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 : Int) = (-21101387194028077472705588598378080585842423155398111091265053935100946691660315984578157214579934126251844058271308844300556427032328801525072914144659761212047 : Int) * 395775704063408119520386416451847459736565437491481586430103016083871836345881419330715172659591417423770612852698014208028316497802734375 * 12150464754006275826222210730231324737775335405316341588884618761640510511637072826965405499119357163203605191465593663292367992546252554240000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) / ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2))))) = N3.frac (-21101387194028077472705588598378080585842423155398111091265053935100946691660315984578157214579934126251844058271308844300556427032328801525072914144659761212047) (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1074990590299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21101387194028077472705588598378080585842423155398111091265053935100946691660315984578157214579934126251844058271308844300556427032328801525072914144659761212047 : Int) * 1074990590299 + (1 : Int) * 935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000) * (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 : Int) = (-21101387193157757495487687960353930127503442701843307722617452940641559891536825921135712496336358382321507557249930614433950226001864822005072914144659761212047 : Int) * 935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 * 1074990590299 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) / ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2))))) + ((q11EdgeS004G037082E0LogUp - q11EdgeS004G037082E0LogDown) / q11EdgeS004G037082E0LogDown)) = N3.frac (-21101387193157757495487687960353930127503442701843307722617452940641559891536825921135712496336358382321507557249930614433950226001864822005072914144659761212047) (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G037082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-21101387193157757495487687960353930127503442701843307722617452940641559891536825921135712496336358382321507557249930614433950226001864822005072914144659761212047 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000) * (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 : Int) = (1275895912363637931279919302262274732625051735579016062096987601726921152189424284701785643518910545637813797587149266547580304176344301763411454979339942924965233 : Int) * 935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) / ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2))))) + ((q11EdgeS004G037082E0LogUp - q11EdgeS004G037082E0LogDown) / q11EdgeS004G037082E0LogDown)) + ((q11EdgeS004G037082E0LogK : Rat) * L2.hi)) = N3.frac (1275895912363637931279919302262274732625051735579016062096987601726921152189424284701785643518910545637813797587149266547580304176344301763411454979339942924965233) (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1499448166463 : Int) * 187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000 ≤ (255179182472553522260166010319678659578005286371646663674577734419679929128046471318727948080205215706355718840597302002482160931594160991673433696501664758302851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98795736708792420620328408529047079875147866016454672797151485385394141326432471589262048244566876697470894590623513694913313647623236477706175095421314191589376 rfl
  have hInt115 : (255179182472553522260166010319678659578005286371646663674577734419679929128046471318727948080205215706355718840597302002482160931594160991673433696501664758302851 : Int) * 1099511627776 < ((1499448166463 : Int)+1) * 187117157211696647723822045245562400961740165241871660468823128929263861879210921535267244686438100313335519948570142414702467085212289335296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88321420502904227103493636716515321086592299225416987671671643543869720552778449946005196441871223615864625357946628719789153437589052857589824904578685808410623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) / ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2))))) + ((q11EdgeS004G037082E0LogK : Rat) * L2.lo))) = N3.frac (1499448166463) 1099511627776 := root129_rdn_cert (1499448166463 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1499448166465 : Int)-1) * 935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 < (1275895912363637931279919302262274732625051735579016062096987601726921152189424284701785643518910545637813797587149266547580304176344301763411454979339942924965233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515319834379875143910896772191402329153662456808377416356598444406512888863577852720718063053738348400693170109665063915145724863433509611881095483457964037111807 rfl
  have hInt119 : (1275895912363637931279919302262274732625051735579016062096987601726921152189424284701785643518910545637813797587149266547580304176344301763411454979339942924965233 : Int) * 1099511627776 ≤ (1499448166465 : Int) * 935585786058483238619110226227812004808700826209358302344115644646319309396054607676336223432190501566677599742850712073512335426061446676480000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 420265951678608094708213454036409675655038369400980885987517200239806420532476754955618160378452153165984429633185648158366610562627937064598904516542035962888192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) / ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2))))) + ((q11EdgeS004G037082E0LogUp - q11EdgeS004G037082E0LogDown) / q11EdgeS004G037082E0LogDown)) + ((q11EdgeS004G037082E0LogK : Rat) * L2.hi))) = N3.frac (1499448166465) 1099511627776 := root129_rup_cert (1499448166465 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G037082E0LogPositive.lo = N3.frac (1499448166463) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G037082E0LogPositive.hi = N3.frac (1499448166465) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1499448166463 : Int) * 1099511627776 = (1499448166463 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) / ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2))))) + ((q11EdgeS004G037082E0LogK : Rat) * L2.lo))) = q11EdgeS004G037082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1499448166465 : Int) * 1099511627776 = (1499448166465 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G037082E0LogY * q11EdgeS004G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082E0LogY) * q11EdgeS004G037082E0LogP6) / ((1 : Rat) - (q11EdgeS004G037082E0LogY ^ 2))))) + ((q11EdgeS004G037082E0LogUp - q11EdgeS004G037082E0LogDown) / q11EdgeS004G037082E0LogDown)) + ((q11EdgeS004G037082E0LogK : Rat) * L2.hi))) = q11EdgeS004G037082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G037082E0LogValue : QI := ⟨((1499448166463 : Rat) / 1099511627776), ((1499448166465 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082E0LogValue_exact : logI q11EdgeS004G037082E0LogArgument = q11EdgeS004G037082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082E0LogArgument q11EdgeS004G037082E0LogK q11EdgeS004G037082E0LogPositive q11EdgeS004G037082E0LogValue q11EdgeS004G037082E0LogK_exact q11EdgeS004G037082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E0LogArgument = N3.frac (188962188889523697711660089026277798523801841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (188962188889523697711660089026277798523801841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188962188889523697711660089026277798523801840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082E0LogPositive.lo = N3.frac (1499448166463) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G037082E0LogPositive.hi = N3.frac (1499448166465) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G037082E0LogValue.lo = N3.frac (1499448166463) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G037082E0LogValue.hi = N3.frac (1499448166465) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1499448166463 : Int) * 1099511627776 = (1499448166463 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G037082E0LogPositive.lo = q11EdgeS004G037082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1499448166465 : Int) * 1099511627776 = (1499448166465 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G037082E0LogPositive.hi = q11EdgeS004G037082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082E0AtanMagnitude : Rat := ((249764705554993745143 : Rat) / 152182625550000000000)
def q11EdgeS004G037082E0AtanReduced : Rat := ((152182625550000000000 : Rat) / 249764705554993745143)
def q11EdgeS004G037082E0AtanRatio : Rat := ((54600545545006254857 : Rat) / 651712036659987490286)
def q11EdgeS004G037082E0AtanDown : Rat := ((23029317909 : Rat) / 274877906944)
def q11EdgeS004G037082E0AtanUp : Rat := ((92117271637 : Rat) / 1099511627776)
def q11EdgeS004G037082E0AtanIndex : Nat := 2
theorem q11EdgeS004G037082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082E0AtanArgument = q11EdgeS004G037082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082E0AtanArgument = N3.frac (249764705554993745143) (152182625550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (152182625550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152182625549999999999 rfl
  have hInt5 : (0 : Int) * 152182625550000000000 ≤ (249764705554993745143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249764705554993745143 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082E0AtanMagnitude = N3.frac (249764705554993745143) (152182625550000000000) := rfl
  have hInt8 : (152182625550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (152182625550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (249764705554993745143 : Int) * 152182625550000000000 = (249764705554993745143 : Int) * 152182625550000000000 := rfl
  have hBridge11 : q11EdgeS004G037082E0AtanArgument = q11EdgeS004G037082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082E0AtanMagnitude = q11EdgeS004G037082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G037082E0AtanMagnitude = N3.frac (249764705554993745143) (152182625550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (152182625550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152182625549999999999 rfl
  have hInt5 : (1 : Int) * 152182625550000000000 < (249764705554993745143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97582080004993745142 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (152182625550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (249764705554993745143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (249764705554993745143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 152182625550000000000 * (249764705554993745143 : Int) = (152182625550000000000 : Int) * 1 * (249764705554993745143 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G037082E0AtanMagnitude) = N3.frac (152182625550000000000) (249764705554993745143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G037082E0AtanReduced = N3.frac (152182625550000000000) (249764705554993745143) := rfl
  have hInt14 : (249764705554993745143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (249764705554993745143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (152182625550000000000 : Int) * 249764705554993745143 = (152182625550000000000 : Int) * 249764705554993745143 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G037082E0AtanMagnitude) = q11EdgeS004G037082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G037082E0AtanIndex_exact : atIdx q11EdgeS004G037082E0AtanReduced = q11EdgeS004G037082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G037082E0AtanReduced = N3.frac (152182625550000000000) (249764705554993745143) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (249764705554993745143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249764705554993745142 rfl
  have hInt12 : (1 : Int) * 249764705554993745143 ≤ (152182625550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 967696298845006254857 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (249764705554993745143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249764705554993745142 rfl
  have hInt24 : (3 : Int) * 249764705554993745143 ≤ (152182625550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468166887735018764571 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (249764705554993745143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249764705554993745142 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (152182625550000000000 : Int) * 8 < (5 : Int) * 249764705554993745143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31362523374968725714 rfl
  have hBridge37 : q11EdgeS004G037082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G037082E0AtanIndex]
theorem q11EdgeS004G037082E0AtanRatio_exact : (q11EdgeS004G037082E0AtanReduced - (q11EdgeS004G037082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082E0AtanReduced * ((q11EdgeS004G037082E0AtanIndex : Rat) / 4)) = q11EdgeS004G037082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G037082E0AtanReduced = N3.frac (152182625550000000000) (249764705554993745143) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G037082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G037082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G037082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (249764705554993745143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (499529411109987490286 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((152182625550000000000 : Int) * 2 - (1 : Int) * 249764705554993745143) * (499529411109987490286 : Int) = (54600545545006254857 : Int) * 249764705554993745143 * 2 := rfl
  have hBridge16 : (q11EdgeS004G037082E0AtanReduced - ((q11EdgeS004G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (54600545545006254857) (499529411109987490286) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (249764705554993745143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (249764705554993745143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152182625550000000000 : Int) * (1 : Int) * (249764705554993745143 : Int) = (76091312775000000000 : Int) * 249764705554993745143 * 2 := rfl
  have hBridge22 : (q11EdgeS004G037082E0AtanReduced * ((q11EdgeS004G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (76091312775000000000) (249764705554993745143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (249764705554993745143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249764705554993745143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 249764705554993745143 + (76091312775000000000 : Int) * 1) * (249764705554993745143 : Int) = (325856018329993745143 : Int) * 1 * 249764705554993745143 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082E0AtanReduced * ((q11EdgeS004G037082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (325856018329993745143) (249764705554993745143) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (499529411109987490286 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (249764705554993745143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (651712036659987490286 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (325856018329993745143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54600545545006254857 : Int) * 249764705554993745143 * (651712036659987490286 : Int) = (54600545545006254857 : Int) * 499529411109987490286 * (325856018329993745143 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082E0AtanReduced - ((q11EdgeS004G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082E0AtanReduced * ((q11EdgeS004G037082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54600545545006254857) (651712036659987490286) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082E0AtanRatio = N3.frac (54600545545006254857) (651712036659987490286) := rfl
  have hInt35 : (651712036659987490286 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (651712036659987490286 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54600545545006254857 : Int) * 651712036659987490286 = (54600545545006254857 : Int) * 651712036659987490286 := rfl
  have hBridge38 : ((q11EdgeS004G037082E0AtanReduced - ((q11EdgeS004G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082E0AtanReduced * ((q11EdgeS004G037082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082E0AtanDown_exact : rdn q11EdgeS004G037082E0AtanRatio = q11EdgeS004G037082E0AtanDown := by
  have hBridge1 : q11EdgeS004G037082E0AtanRatio = N3.frac (54600545545006254857) (651712036659987490286) := rfl
  have hInt2 : 0 < (651712036659987490286 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92117271636 : Int) * 651712036659987490286 ≤ (54600545545006254857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188594530884202780136 rfl
  have hInt4 : (54600545545006254857 : Int) * 1099511627776 < ((92117271636 : Int)+1) * 651712036659987490286 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463117505775784710149 rfl
  have hBridge5 : (rdn q11EdgeS004G037082E0AtanRatio) = N3.frac (92117271636) 1099511627776 := root129_rdn_cert (92117271636 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92117271636 : Int) * 274877906944 = (23029317909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082E0AtanRatio) = q11EdgeS004G037082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082E0AtanUp_exact : rup q11EdgeS004G037082E0AtanRatio = q11EdgeS004G037082E0AtanUp := by
  have hBridge1 : q11EdgeS004G037082E0AtanRatio = N3.frac (54600545545006254857) (651712036659987490286) := rfl
  have hInt2 : 0 < (651712036659987490286 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92117271637 : Int)-1) * 651712036659987490286 < (54600545545006254857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188594530884202780135 rfl
  have hInt4 : (54600545545006254857 : Int) * 1099511627776 ≤ (92117271637 : Int) * 651712036659987490286 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463117505775784710150 rfl
  have hBridge5 : (rup q11EdgeS004G037082E0AtanRatio) = N3.frac (92117271637) 1099511627776 := root129_rup_cert (92117271637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082E0AtanUp = N3.frac (92117271637) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92117271637 : Int) * 1099511627776 = (92117271637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082E0AtanRatio) = q11EdgeS004G037082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082E0AtanH0 : Rat := ((945901769680067021112501169311362954239443298455185157021316995184433370666408889471049089815475181957638871314389397 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G037082E0AtanH1 : Rat := ((12495559004070197834118887085407352639224094804808420557205291362059653469398621535142433101769 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G037082E0AtanH2 : Rat := ((33049031378150944063314188492098104286220126315222604079513039828998437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G037082E0AtanH3 : Rat := ((62458028517832878679052639280993587864892453335 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G037082E0AtanH4 : Rat := ((826363355634873464419967 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G037082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082E0AtanP1 : Rat := ((530349483353788132281 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G037082E0AtanP2 : Rat := ((281270574493629995218693963988878354262961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G037082E0AtanP3 : Rat := ((149171703865319845973232049077022950589005758009965026526744041 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G037082E0AtanP4 : Rat := ((79113136075976660441229185742582114387984228845264156645640169938708197761536487521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G037082E0AtanP5 : Rat := ((41957610844392159236284834553539606442448857479840370187096369662761684054895648974315880583887653765401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G037082E0AtanP6 : Rat := ((22252197234082679875827870185136221078798090679207799454910254100339002640267257090669657871331164036054868405279416729009681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G037082E0AtanH6_exact : hsum (-q11EdgeS004G037082E0AtanDown ^ 2) 6 0 = q11EdgeS004G037082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge8 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (-530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082E0AtanH5_exact : hsum (-q11EdgeS004G037082E0AtanDown ^ 2) 5 1 = q11EdgeS004G037082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge8 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (-530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-530349483353788132281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH6)) = q11EdgeS004G037082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E0AtanDown ^ 2) 5 0 q11EdgeS004G037082E0AtanH6 q11EdgeS004G037082E0AtanH5 q11EdgeS004G037082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e6f07ae12c90ecbb : q11EdgeS004G037082E0AtanH4 = N3.frac (826363355634873464419967) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanH4_exact : hsum (-q11EdgeS004G037082E0AtanDown ^ 2) 4 2 = q11EdgeS004G037082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge8 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (-530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E0AtanH4 = N3.frac (826363355634873464419967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e6f07ae12c90ecbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-530349483353788132281 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-530349483353788132281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH5) = N3.frac (-530349483353788132281) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-530349483353788132281 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826363355634873464419967 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH5)) = N3.frac (826363355634873464419967) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826363355634873464419967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826363355634873464419967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH5)) = q11EdgeS004G037082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E0AtanDown ^ 2) 4 1 q11EdgeS004G037082E0AtanH5 q11EdgeS004G037082E0AtanH4 q11EdgeS004G037082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9d15c7e5d7584c6d : q11EdgeS004G037082E0AtanH3 = N3.frac (62458028517832878679052639280993587864892453335) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanH3_exact : hsum (-q11EdgeS004G037082E0AtanDown ^ 2) 3 3 = q11EdgeS004G037082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge8 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (-530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E0AtanH3 = N3.frac (62458028517832878679052639280993587864892453335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9d15c7e5d7584c6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E0AtanH4 = N3.frac (826363355634873464419967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e6f07ae12c90ecbb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-530349483353788132281 : Int) * (826363355634873464419967 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-48695708747050869644563339254885447992628303 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH4) = N3.frac (-48695708747050869644563339254885447992628303) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-48695708747050869644563339254885447992628303 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62458028517832878679052639280993587864892453335 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH4)) = N3.frac (62458028517832878679052639280993587864892453335) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62458028517832878679052639280993587864892453335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62458028517832878679052639280993587864892453335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH4)) = q11EdgeS004G037082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E0AtanDown ^ 2) 3 2 q11EdgeS004G037082E0AtanH4 q11EdgeS004G037082E0AtanH3 q11EdgeS004G037082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0f691d3174a125c9 : q11EdgeS004G037082E0AtanH2 = N3.frac (33049031378150944063314188492098104286220126315222604079513039828998437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanH2_exact : hsum (-q11EdgeS004G037082E0AtanDown ^ 2) 2 4 = q11EdgeS004G037082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge8 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (-530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E0AtanH2 = N3.frac (33049031378150944063314188492098104286220126315222604079513039828998437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0f691d3174a125c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E0AtanH3 = N3.frac (62458028517832878679052639280993587864892453335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9d15c7e5d7584c6d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-530349483353788132281 : Int) * (62458028517832878679052639280993587864892453335 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-33124583155728832743114819022016140740167122669476243441321599607135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH3) = N3.frac (-33124583155728832743114819022016140740167122669476243441321599607135) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-33124583155728832743114819022016140740167122669476243441321599607135 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33049031378150944063314188492098104286220126315222604079513039828998437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH3)) = N3.frac (33049031378150944063314188492098104286220126315222604079513039828998437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33049031378150944063314188492098104286220126315222604079513039828998437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33049031378150944063314188492098104286220126315222604079513039828998437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH3)) = q11EdgeS004G037082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E0AtanDown ^ 2) 2 3 q11EdgeS004G037082E0AtanH3 q11EdgeS004G037082E0AtanH2 q11EdgeS004G037082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_433e48e9d2b8c544 : q11EdgeS004G037082E0AtanH1 = N3.frac (12495559004070197834118887085407352639224094804808420557205291362059653469398621535142433101769) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanH1_exact : hsum (-q11EdgeS004G037082E0AtanDown ^ 2) 1 5 = q11EdgeS004G037082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge8 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (-530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E0AtanH1 = N3.frac (12495559004070197834118887085407352639224094804808420557205291362059653469398621535142433101769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_433e48e9d2b8c544
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E0AtanH2 = N3.frac (33049031378150944063314188492098104286220126315222604079513039828998437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0f691d3174a125c9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-530349483353788132281 : Int) * (33049031378150944063314188492098104286220126315222604079513039828998437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-17527536716745485764912785064805610950983500057915582237777935321111779047844191649098244797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH2) = N3.frac (-17527536716745485764912785064805610950983500057915582237777935321111779047844191649098244797) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-17527536716745485764912785064805610950983500057915582237777935321111779047844191649098244797 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12495559004070197834118887085407352639224094804808420557205291362059653469398621535142433101769 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH2)) = N3.frac (12495559004070197834118887085407352639224094804808420557205291362059653469398621535142433101769) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12495559004070197834118887085407352639224094804808420557205291362059653469398621535142433101769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12495559004070197834118887085407352639224094804808420557205291362059653469398621535142433101769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH2)) = q11EdgeS004G037082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E0AtanDown ^ 2) 1 4 q11EdgeS004G037082E0AtanH2 q11EdgeS004G037082E0AtanH1 q11EdgeS004G037082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a2c31787e8f73d2 : q11EdgeS004G037082E0AtanH0 = N3.frac (945901769680067021112501169311362954239443298455185157021316995184433370666408889471049089815475181957638871314389397) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanH0_exact : hsum (-q11EdgeS004G037082E0AtanDown ^ 2) 0 6 = q11EdgeS004G037082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge8 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (-530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082E0AtanH0 = N3.frac (945901769680067021112501169311362954239443298455185157021316995184433370666408889471049089815475181957638871314389397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4a2c31787e8f73d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082E0AtanH1 = N3.frac (12495559004070197834118887085407352639224094804808420557205291362059653469398621535142433101769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_433e48e9d2b8c544
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-530349483353788132281 : Int) * (12495559004070197834118887085407352639224094804808420557205291362059653469398621535142433101769 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-2209004420675134932963233098342752945287927740389653426188814855229309460242740866106691942693100649270614702368363 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH1) = N3.frac (-2209004420675134932963233098342752945287927740389653426188814855229309460242740866106691942693100649270614702368363) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-2209004420675134932963233098342752945287927740389653426188814855229309460242740866106691942693100649270614702368363 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (945901769680067021112501169311362954239443298455185157021316995184433370666408889471049089815475181957638871314389397 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH1)) = N3.frac (945901769680067021112501169311362954239443298455185157021316995184433370666408889471049089815475181957638871314389397) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (945901769680067021112501169311362954239443298455185157021316995184433370666408889471049089815475181957638871314389397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (945901769680067021112501169311362954239443298455185157021316995184433370666408889471049089815475181957638871314389397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082E0AtanDown ^ 2)) * q11EdgeS004G037082E0AtanH1)) = q11EdgeS004G037082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082E0AtanDown ^ 2) 0 5 q11EdgeS004G037082E0AtanH1 q11EdgeS004G037082E0AtanH0 q11EdgeS004G037082E0AtanH1_exact hBridge33
theorem q11EdgeS004G037082E0AtanP0_exact : (q11EdgeS004G037082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G037082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be0806278b1228ca : q11EdgeS004G037082E0AtanP1 = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanP1_exact : (q11EdgeS004G037082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G037082E0AtanP1 = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_be0806278b1228ca
  have hBridge2 : q11EdgeS004G037082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge10 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (530349483353788132281 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E0AtanP0 * (q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (530349483353788132281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (530349483353788132281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E0AtanP0 * (q11EdgeS004G037082E0AtanDown ^ 2)) = q11EdgeS004G037082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0AtanDown ^ 2) 0 q11EdgeS004G037082E0AtanP0 q11EdgeS004G037082E0AtanP1 q11EdgeS004G037082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8bb029d41c87595d : q11EdgeS004G037082E0AtanP2 = N3.frac (281270574493629995218693963988878354262961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanP2_exact : (q11EdgeS004G037082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G037082E0AtanP2 = N3.frac (281270574493629995218693963988878354262961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8bb029d41c87595d
  have hBridge2 : q11EdgeS004G037082E0AtanP1 = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_be0806278b1228ca
  have hBridge3 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge10 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (530349483353788132281 : Int) * (530349483353788132281 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (281270574493629995218693963988878354262961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E0AtanP1 * (q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (281270574493629995218693963988878354262961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281270574493629995218693963988878354262961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (281270574493629995218693963988878354262961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E0AtanP1 * (q11EdgeS004G037082E0AtanDown ^ 2)) = q11EdgeS004G037082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0AtanDown ^ 2) 1 q11EdgeS004G037082E0AtanP1 q11EdgeS004G037082E0AtanP2 q11EdgeS004G037082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e0aace8e04d881f : q11EdgeS004G037082E0AtanP3 = N3.frac (149171703865319845973232049077022950589005758009965026526744041) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanP3_exact : (q11EdgeS004G037082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G037082E0AtanP3 = N3.frac (149171703865319845973232049077022950589005758009965026526744041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2e0aace8e04d881f
  have hBridge2 : q11EdgeS004G037082E0AtanP2 = N3.frac (281270574493629995218693963988878354262961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8bb029d41c87595d
  have hBridge3 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge10 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (281270574493629995218693963988878354262961 : Int) * (530349483353788132281 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (149171703865319845973232049077022950589005758009965026526744041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E0AtanP2 * (q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (149171703865319845973232049077022950589005758009965026526744041) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149171703865319845973232049077022950589005758009965026526744041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (149171703865319845973232049077022950589005758009965026526744041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E0AtanP2 * (q11EdgeS004G037082E0AtanDown ^ 2)) = q11EdgeS004G037082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0AtanDown ^ 2) 2 q11EdgeS004G037082E0AtanP2 q11EdgeS004G037082E0AtanP3 q11EdgeS004G037082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_84c3d98b53940ac5 : q11EdgeS004G037082E0AtanP4 = N3.frac (79113136075976660441229185742582114387984228845264156645640169938708197761536487521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanP4_exact : (q11EdgeS004G037082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G037082E0AtanP4 = N3.frac (79113136075976660441229185742582114387984228845264156645640169938708197761536487521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_84c3d98b53940ac5
  have hBridge2 : q11EdgeS004G037082E0AtanP3 = N3.frac (149171703865319845973232049077022950589005758009965026526744041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2e0aace8e04d881f
  have hBridge3 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge10 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149171703865319845973232049077022950589005758009965026526744041 : Int) * (530349483353788132281 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (79113136075976660441229185742582114387984228845264156645640169938708197761536487521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E0AtanP3 * (q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (79113136075976660441229185742582114387984228845264156645640169938708197761536487521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79113136075976660441229185742582114387984228845264156645640169938708197761536487521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (79113136075976660441229185742582114387984228845264156645640169938708197761536487521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E0AtanP3 * (q11EdgeS004G037082E0AtanDown ^ 2)) = q11EdgeS004G037082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0AtanDown ^ 2) 3 q11EdgeS004G037082E0AtanP3 q11EdgeS004G037082E0AtanP4 q11EdgeS004G037082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9c9d5d3e8d107656 : q11EdgeS004G037082E0AtanP5 = N3.frac (41957610844392159236284834553539606442448857479840370187096369662761684054895648974315880583887653765401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanP5_exact : (q11EdgeS004G037082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G037082E0AtanP5 = N3.frac (41957610844392159236284834553539606442448857479840370187096369662761684054895648974315880583887653765401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9c9d5d3e8d107656
  have hBridge2 : q11EdgeS004G037082E0AtanP4 = N3.frac (79113136075976660441229185742582114387984228845264156645640169938708197761536487521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_84c3d98b53940ac5
  have hBridge3 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge10 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79113136075976660441229185742582114387984228845264156645640169938708197761536487521 : Int) * (530349483353788132281 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (41957610844392159236284834553539606442448857479840370187096369662761684054895648974315880583887653765401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E0AtanP4 * (q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (41957610844392159236284834553539606442448857479840370187096369662761684054895648974315880583887653765401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41957610844392159236284834553539606442448857479840370187096369662761684054895648974315880583887653765401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (41957610844392159236284834553539606442448857479840370187096369662761684054895648974315880583887653765401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E0AtanP4 * (q11EdgeS004G037082E0AtanDown ^ 2)) = q11EdgeS004G037082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0AtanDown ^ 2) 4 q11EdgeS004G037082E0AtanP4 q11EdgeS004G037082E0AtanP5 q11EdgeS004G037082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_648e196b78599aa7 : q11EdgeS004G037082E0AtanP6 = N3.frac (22252197234082679875827870185136221078798090679207799454910254100339002640267257090669657871331164036054868405279416729009681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanP6_exact : (q11EdgeS004G037082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G037082E0AtanP6 = N3.frac (22252197234082679875827870185136221078798090679207799454910254100339002640267257090669657871331164036054868405279416729009681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_648e196b78599aa7
  have hBridge2 : q11EdgeS004G037082E0AtanP5 = N3.frac (41957610844392159236284834553539606442448857479840370187096369662761684054895648974315880583887653765401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9c9d5d3e8d107656
  have hBridge3 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23029317909 : Int) * (23029317909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (530349483353788132281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082E0AtanDown ^ 2) = (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanDown) := pow_two q11EdgeS004G037082E0AtanDown
  have hBridge10 : (q11EdgeS004G037082E0AtanDown ^ 2) = N3.frac (530349483353788132281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41957610844392159236284834553539606442448857479840370187096369662761684054895648974315880583887653765401 : Int) * (530349483353788132281 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (22252197234082679875827870185136221078798090679207799454910254100339002640267257090669657871331164036054868405279416729009681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082E0AtanP5 * (q11EdgeS004G037082E0AtanDown ^ 2)) = N3.frac (22252197234082679875827870185136221078798090679207799454910254100339002640267257090669657871331164036054868405279416729009681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22252197234082679875827870185136221078798090679207799454910254100339002640267257090669657871331164036054868405279416729009681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (22252197234082679875827870185136221078798090679207799454910254100339002640267257090669657871331164036054868405279416729009681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082E0AtanP5 * (q11EdgeS004G037082E0AtanDown ^ 2)) = q11EdgeS004G037082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082E0AtanDown ^ 2) 5 q11EdgeS004G037082E0AtanP5 q11EdgeS004G037082E0AtanP6 q11EdgeS004G037082E0AtanP5_exact hBridge19
def q11EdgeS004G037082E0AtanSeries : QI := ⟨((1645912651516848825989148745536286563759937557564674371262941789679952933715913984209186062490421203076376602566959269408444395759903693881624895246023 : Rat) / (385 * 2 ^ 494)), ((1645912651534788485136692010442816930065808222463125386858800594249553311667387268715291381388237292012993794144459235481519540649355707371276692009273 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS004G037082E0AtanShifted : QI := ⟨((1027662761863505506559277459773901702176230091247127167673058989516386406448058099254237894201552429832499790855182939406277304516138592703815120312300797415488777751 : Rat) / (36716461181640625 * 2 ^ 494)), ((205532552373043273155712966382616865298349288955000032643229810176642839715051620559280894570726077383923909572301693763298077701602979218898259263764763857365074837 : Rat) / (7343292236328125 * 2 ^ 494))⟩
def q11EdgeS004G037082E0AtanPositive : QI := ⟨((384435571084849486331777622091488661372322463775290229411142796107767103945677882782148510858185995518297974553980785612818017118400553110458914749105468002937502827 : Rat) / (7343292236328125 * 2 ^ 494)), ((1922177855425958290887565116908123251560581132822061400627813497256647795395282975495532321376176760957877737976850116918807336525142674800898464366398221181671936489 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS004G037082E0AtanValue : QI := ⟨((1125420241395 : Rat) / 1099511627776), ((1125420241397 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9052952f7abd31b0 : q11EdgeS004G037082E0AtanSeries.lo = N3.frac (1645912651516848825989148745536286563759937557564674371262941789679952933715913984209186062490421203076376602566959269408444395759903693881624895246023) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4cd53f908b87c40 : q11EdgeS004G037082E0AtanSeries.hi = N3.frac (1645912651534788485136692010442816930065808222463125386858800594249553311667387268715291381388237292012993794144459235481519540649355707371276692009273) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanSeries_exact : atser q11EdgeS004G037082E0AtanRatio = q11EdgeS004G037082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082E0AtanRatio q11EdgeS004G037082E0AtanDown q11EdgeS004G037082E0AtanUp q11EdgeS004G037082E0AtanH0 q11EdgeS004G037082E0AtanP6 q11EdgeS004G037082E0AtanSeries
    q11EdgeS004G037082E0AtanDown_exact q11EdgeS004G037082E0AtanUp_exact q11EdgeS004G037082E0AtanH0_exact q11EdgeS004G037082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E0AtanDown = N3.frac (23029317909) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G037082E0AtanUp = N3.frac (92117271637) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082E0AtanH0 = N3.frac (945901769680067021112501169311362954239443298455185157021316995184433370666408889471049089815475181957638871314389397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4a2c31787e8f73d2
  have hBridge7 : q11EdgeS004G037082E0AtanP6 = N3.frac (22252197234082679875827870185136221078798090679207799454910254100339002640267257090669657871331164036054868405279416729009681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_648e196b78599aa7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (23029317909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23029317909 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G037082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (23029317909 : Int) * (945901769680067021112501169311362954239443298455185157021316995184433370666408889471049089815475181957638871314389397 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (21783472564647960649626404282205612079265559027304027570501992571966938181105165503012432341105672113202086538515014109731810873 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanH0) = N3.frac (21783472564647960649626404282205612079265559027304027570501992571966938181105165503012432341105672113202086538515014109731810873) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23029317909 : Int) * (22252197234082679875827870185136221078798090679207799454910254100339002640267257090669657871331164036054868405279416729009681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (512452924277460524851116667055884721694548169873686149919445152740677676474705028264465988819149593605335102672339541826456846487677029 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanP6) = N3.frac (512452924277460524851116667055884721694548169873686149919445152740677676474705028264465988819149593605335102672339541826456846487677029) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (512452924277460524851116667055884721694548169873686149919445152740677676474705028264465988819149593605335102672339541826456846487677029 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (39419455713650809603932051311991132438042166913360473070726550210821359728823463712651229909165353354256546359410733986650526652898233 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanP6) / (13 : Rat)) = N3.frac (39419455713650809603932051311991132438042166913360473070726550210821359728823463712651229909165353354256546359410733986650526652898233) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((21783472564647960649626404282205612079265559027304027570501992571966938181105165503012432341105672113202086538515014109731810873 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (39419455713650809603932051311991132438042166913360473070726550210821359728823463712651229909165353354256546359410733986650526652898233 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (1645912651516848825989148745536286563759937557564674371262941789679952933715913984209186062490421203076376602566959269408444395759903693881624895246023 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanH0) - ((q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanP6) / (13 : Rat))) = N3.frac (1645912651516848825989148745536286563759937557564674371262941789679952933715913984209186062490421203076376602566959269408444395759903693881624895246023) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((21783472564647960649626404282205612079265559027304027570501992571966938181105165503012432341105672113202086538515014109731810873 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (39419455713650809603932051311991132438042166913360473070726550210821359728823463712651229909165353354256546359410733986650526652898233 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (1645912651516879178970048256659681591439447790736651663731465077244217393159576316656177256557479944523406659889042046949141142025073414787147626885433 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanH0) + ((q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanP6) / (13 : Rat))) = N3.frac (1645912651516879178970048256659681591439447790736651663731465077244217393159576316656177256557479944523406659889042046949141142025073414787147626885433) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((92117271637 : Int) * 274877906944 - (23029317909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G037082E0AtanUp - q11EdgeS004G037082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((1645912651516879178970048256659681591439447790736651663731465077244217393159576316656177256557479944523406659889042046949141142025073414787147626885433 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (1645912651534788485136692010442816930065808222463125386858800594249553311667387268715291381388237292012993794144459235481519540649355707371276692009273 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanH0) + ((q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G037082E0AtanUp - q11EdgeS004G037082E0AtanDown)) = N3.frac (1645912651534788485136692010442816930065808222463125386858800594249553311667387268715291381388237292012993794144459235481519540649355707371276692009273) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G037082E0AtanSeries.lo = N3.frac (1645912651516848825989148745536286563759937557564674371262941789679952933715913984209186062490421203076376602566959269408444395759903693881624895246023) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9052952f7abd31b0
  have hBridge52 : q11EdgeS004G037082E0AtanSeries.hi = N3.frac (1645912651534788485136692010442816930065808222463125386858800594249553311667387268715291381388237292012993794144459235481519540649355707371276692009273) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4cd53f908b87c40
  have hInt53 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (1645912651516848825989148745536286563759937557564674371262941789679952933715913984209186062490421203076376602566959269408444395759903693881624895246023 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (1645912651516848825989148745536286563759937557564674371262941789679952933715913984209186062490421203076376602566959269408444395759903693881624895246023 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanH0) - ((q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanP6) / (13 : Rat))) = q11EdgeS004G037082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (1645912651534788485136692010442816930065808222463125386858800594249553311667387268715291381388237292012993794144459235481519540649355707371276692009273 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (1645912651534788485136692010442816930065808222463125386858800594249553311667387268715291381388237292012993794144459235481519540649355707371276692009273 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanH0) + ((q11EdgeS004G037082E0AtanDown * q11EdgeS004G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G037082E0AtanUp - q11EdgeS004G037082E0AtanDown)) = q11EdgeS004G037082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4741f32e80c8e895 : q11EdgeS004G037082E0AtanShifted.lo = N3.frac (1027662761863505506559277459773901702176230091247127167673058989516386406448058099254237894201552429832499790855182939406277304516138592703815120312300797415488777751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c510b9a3120a2bb : q11EdgeS004G037082E0AtanShifted.hi = N3.frac (205532552373043273155712966382616865298349288955000032643229810176642839715051620559280894570726077383923909572301693763298077701602979218898259263764763857365074837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanShifted_exact : atanS q11EdgeS004G037082E0AtanReduced = q11EdgeS004G037082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082E0AtanReduced q11EdgeS004G037082E0AtanRatio q11EdgeS004G037082E0AtanIndex q11EdgeS004G037082E0AtanSeries q11EdgeS004G037082E0AtanShifted
    q11EdgeS004G037082E0AtanIndex_exact q11EdgeS004G037082E0AtanRatio_exact q11EdgeS004G037082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082E0AtanSeries.lo = N3.frac (1645912651516848825989148745536286563759937557564674371262941789679952933715913984209186062490421203076376602566959269408444395759903693881624895246023) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9052952f7abd31b0
  have hBridge9 : q11EdgeS004G037082E0AtanSeries.hi = N3.frac (1645912651534788485136692010442816930065808222463125386858800594249553311667387268715291381388237292012993794144459235481519540649355707371276692009273) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4cd53f908b87c40
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((463647609000806116214 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (1645912651516848825989148745536286563759937557564674371262941789679952933715913984209186062490421203076376602566959269408444395759903693881624895246023 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (1027662761863505506559277459773901702176230091247127167673058989516386406448058099254237894201552429832499790855182939406277304516138592703815120312300797415488777751 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G037082E0AtanSeries.lo) = N3.frac (1027662761863505506559277459773901702176230091247127167673058989516386406448058099254237894201552429832499790855182939406277304516138592703815120312300797415488777751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((463647609000806116215 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (1645912651534788485136692010442816930065808222463125386858800594249553311667387268715291381388237292012993794144459235481519540649355707371276692009273 : Int) * 1000000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (205532552373043273155712966382616865298349288955000032643229810176642839715051620559280894570726077383923909572301693763298077701602979218898259263764763857365074837 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G037082E0AtanSeries.hi) = N3.frac (205532552373043273155712966382616865298349288955000032643229810176642839715051620559280894570726077383923909572301693763298077701602979218898259263764763857365074837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082E0AtanShifted.lo = N3.frac (1027662761863505506559277459773901702176230091247127167673058989516386406448058099254237894201552429832499790855182939406277304516138592703815120312300797415488777751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4741f32e80c8e895
  have hBridge21 : q11EdgeS004G037082E0AtanShifted.hi = N3.frac (205532552373043273155712966382616865298349288955000032643229810176642839715051620559280894570726077383923909572301693763298077701602979218898259263764763857365074837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3c510b9a3120a2bb
  have hInt22 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (1027662761863505506559277459773901702176230091247127167673058989516386406448058099254237894201552429832499790855182939406277304516138592703815120312300797415488777751 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (1027662761863505506559277459773901702176230091247127167673058989516386406448058099254237894201552429832499790855182939406277304516138592703815120312300797415488777751 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G037082E0AtanSeries.lo) = q11EdgeS004G037082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt27 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt28 : (205532552373043273155712966382616865298349288955000032643229810176642839715051620559280894570726077383923909572301693763298077701602979218898259263764763857365074837 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (205532552373043273155712966382616865298349288955000032643229810176642839715051620559280894570726077383923909572301693763298077701602979218898259263764763857365074837 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G037082E0AtanSeries.hi) = q11EdgeS004G037082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4a6382ea702964d0 : q11EdgeS004G037082E0AtanPositive.lo = N3.frac (384435571084849486331777622091488661372322463775290229411142796107767103945677882782148510858185995518297974553980785612818017118400553110458914749105468002937502827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29a78fcafc97e1ef : q11EdgeS004G037082E0AtanPositive.hi = N3.frac (1922177855425958290887565116908123251560581132822061400627813497256647795395282975495532321376176760957877737976850116918807336525142674800898464366398221181671936489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082E0AtanPositive_exact : atanP q11EdgeS004G037082E0AtanMagnitude = q11EdgeS004G037082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082E0AtanMagnitude q11EdgeS004G037082E0AtanReduced q11EdgeS004G037082E0AtanShifted q11EdgeS004G037082E0AtanPositive
    q11EdgeS004G037082E0AtanReduced_exact q11EdgeS004G037082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E0AtanMagnitude = N3.frac (249764705554993745143) (152182625550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (152182625550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152182625549999999999 rfl
  have hInt7 : (1 : Int) * 152182625550000000000 < (249764705554993745143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97582080004993745142 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G037082E0AtanShifted.lo = N3.frac (1027662761863505506559277459773901702176230091247127167673058989516386406448058099254237894201552429832499790855182939406277304516138592703815120312300797415488777751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4741f32e80c8e895
  have hBridge24 : q11EdgeS004G037082E0AtanShifted.hi = N3.frac (205532552373043273155712966382616865298349288955000032643229810176642839715051620559280894570726077383923909572301693763298077701602979218898259263764763857365074837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3c510b9a3120a2bb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt32 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) - (205532552373043273155712966382616865298349288955000032643229810176642839715051620559280894570726077383923909572301693763298077701602979218898259263764763857365074837 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (384435571084849486331777622091488661372322463775290229411142796107767103945677882782148510858185995518297974553980785612818017118400553110458914749105468002937502827 : Int) * 100000000000000000000 * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082E0AtanShifted.hi) = N3.frac (384435571084849486331777622091488661372322463775290229411142796107767103945677882782148510858185995518297974553980785612818017118400553110458914749105468002937502827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (1027662761863505506559277459773901702176230091247127167673058989516386406448058099254237894201552429832499790855182939406277304516138592703815120312300797415488777751 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (1922177855425958290887565116908123251560581132822061400627813497256647795395282975495532321376176760957877737976850116918807336525142674800898464366398221181671936489 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082E0AtanShifted.lo) = N3.frac (1922177855425958290887565116908123251560581132822061400627813497256647795395282975495532321376176760957877737976850116918807336525142674800898464366398221181671936489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G037082E0AtanPositive.lo = N3.frac (384435571084849486331777622091488661372322463775290229411142796107767103945677882782148510858185995518297974553980785612818017118400553110458914749105468002937502827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a6382ea702964d0
  have hBridge46 : q11EdgeS004G037082E0AtanPositive.hi = N3.frac (1922177855425958290887565116908123251560581132822061400627813497256647795395282975495532321376176760957877737976850116918807336525142674800898464366398221181671936489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_29a78fcafc97e1ef
  have hInt47 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (384435571084849486331777622091488661372322463775290229411142796107767103945677882782148510858185995518297974553980785612818017118400553110458914749105468002937502827 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (384435571084849486331777622091488661372322463775290229411142796107767103945677882782148510858185995518297974553980785612818017118400553110458914749105468002937502827 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082E0AtanShifted.hi) = q11EdgeS004G037082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (1922177855425958290887565116908123251560581132822061400627813497256647795395282975495532321376176760957877737976850116918807336525142674800898464366398221181671936489 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (1922177855425958290887565116908123251560581132822061400627813497256647795395282975495532321376176760957877737976850116918807336525142674800898464366398221181671936489 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082E0AtanShifted.lo) = q11EdgeS004G037082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G037082E0AtanValue_exact : atanI q11EdgeS004G037082E0AtanArgument = q11EdgeS004G037082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082E0AtanArgument q11EdgeS004G037082E0AtanMagnitude q11EdgeS004G037082E0AtanPositive q11EdgeS004G037082E0AtanValue
    q11EdgeS004G037082E0AtanMagnitude_exact q11EdgeS004G037082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E0AtanArgument = N3.frac (249764705554993745143) (152182625550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (152182625550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152182625549999999999 rfl
  have hInt7 : (0 : Int) * 152182625550000000000 ≤ (249764705554993745143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249764705554993745143 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082E0AtanPositive.lo = N3.frac (384435571084849486331777622091488661372322463775290229411142796107767103945677882782148510858185995518297974553980785612818017118400553110458914749105468002937502827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a6382ea702964d0
  have hBridge10 : q11EdgeS004G037082E0AtanPositive.hi = N3.frac (1922177855425958290887565116908123251560581132822061400627813497256647795395282975495532321376176760957877737976850116918807336525142674800898464366398221181671936489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_29a78fcafc97e1ef
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1125420241395 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) ≤ (384435571084849486331777622091488661372322463775290229411142796107767103945677882782148510858185995518297974553980785612818017118400553110458914749105468002937502827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 255459734981397788001376832800599985442877781020959434609788556760389337452072165559228992572200190040597531491033462711739511680584494425849427812097682911371722752 rfl
  have hInt13 : (384435571084849486331777622091488661372322463775290229411142796107767103945677882782148510858185995518297974553980785612818017118400553110458914749105468002937502827 : Int) * 1099511627776 < ((1125420241395 : Int)+1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 120125637478495027336721583908890335717500433018419906977953764944538199874680885611495335452626187739569146159510771605369072893329877400063608987902317088628277247 rfl
  have hBridge14 : (rdn q11EdgeS004G037082E0AtanPositive.lo) = N3.frac (1125420241395) 1099511627776 := root129_rdn_cert (1125420241395 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1125420241397 : Int)-1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) < (1922177855425958290887565116908123251560581132822061400627813497256647795395282975495532321376176760957877737976850116918807336525142674800898464366398221181671936489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1280481428025772044846350338416411251410516869643158669374931247378284852052894622590121056582031740365233478892119891697671196214731445000083785690993106238480318463 rfl
  have hInt17 : (1922177855425958290887565116908123251560581132822061400627813497256647795395282975495532321376176760957877737976850116918807336525142674800898464366398221181671936489 : Int) * 1099511627776 ≤ (1125420241397 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 597445434273692031844141745131040354391374200553738038563780361146352834580870633263500583542100148535599909360601279887871726654840414129481398309006893761519681536 rfl
  have hBridge18 : (rup q11EdgeS004G037082E0AtanPositive.hi) = N3.frac (1125420241397) 1099511627776 := root129_rup_cert (1125420241397 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082E0AtanValue.lo = N3.frac (1125420241395) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G037082E0AtanValue.hi = N3.frac (1125420241397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125420241395 : Int) * 1099511627776 = (1125420241395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082E0AtanPositive.lo) = q11EdgeS004G037082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1125420241397 : Int) * 1099511627776 = (1125420241397 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082E0AtanPositive.hi) = q11EdgeS004G037082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082E0 : EV := ⟨⟨((567322159693 : Rat) / 1099511627776), ((283661079849 : Rat) / 549755813888)⟩, ⟨((1499448166463 : Rat) / 2199023255552), ((1499448166465 : Rat) / 2199023255552)⟩, ⟨((1125420241395 : Rat) / 1099511627776), ((1125420241397 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G037082E0AtU_exact : edge q11EdgeS004G037082E0U q11EdgeS004G037082Y = q11EdgeS004G037082E0 := by
  refine q11Edge082_exact q11EdgeS004G037082E0U q11EdgeS004G037082Y q11EdgeS004G037082E0LogArgument q11EdgeS004G037082E0AtanArgument q11EdgeS004G037082E0LogValue q11EdgeS004G037082E0AtanValue q11EdgeS004G037082E0
    q11EdgeS004G037082E0LogArgument_exact q11EdgeS004G037082E0AtanArgument_exact q11EdgeS004G037082E0LogValue_exact q11EdgeS004G037082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082E0U = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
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
  have hInt18 : (0 : Int) * 6951124093976657645000 ≤ (11738941161084706021721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11738941161084706021721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082E0LogValue.lo = N3.frac (1499448166463) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G037082E0LogValue.hi = N3.frac (1499448166465) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1499448166463 : Int) * (2199023255552 : Int) = (1499448166463 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.lo) = N3.frac (1499448166463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1499448166465 : Int) * (2199023255552 : Int) = (1499448166465 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.hi) = N3.frac (1499448166465) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082E0AtanValue.lo = N3.frac (1125420241395) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G037082E0AtanValue.hi = N3.frac (1125420241397) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1499448166463 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-699575089089 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.lo) - (1 : Rat)) = N3.frac (-699575089089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11738941161084706021721 : Int) * (-699575089089 : Int) * (15285683534882496088403649495040000 : Int) = (-8212270808576362315020843344102169 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.lo) - (1 : Rat))) = N3.frac (-8212270808576362315020843344102169) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (1125420241395 : Int) * (11941940261626950069065351168 : Int) = (12577597089972620387790234375 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082E0AtanValue.lo) = N3.frac (12577597089972620387790234375) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8212270808576362315020843344102169 : Int) * 11941940261626950069065351168 + (12577597089972620387790234375 : Int) * 15285683534882496088403649495040000) * (15285683534882496088403649495040000 : Int) = (7887053466588591781350656655897831 : Int) * 15285683534882496088403649495040000 * 11941940261626950069065351168 := rfl
  have hBridge57 : ((q11EdgeS004G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E0AtanValue.lo)) = N3.frac (7887053466588591781350656655897831) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1499448166465 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-699575089087 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.hi) - (1 : Rat)) = N3.frac (-699575089087) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11738941161084706021721 : Int) * (-699575089087 : Int) * (15285683534882496088403649495040000 : Int) = (-8212270808552884432698673932058727 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.hi) - (1 : Rat))) = N3.frac (-8212270808552884432698673932058727) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (1125420241397 : Int) * (11941940261626950069065351168 : Int) = (12577597089994972210917890625 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082E0AtanValue.hi) = N3.frac (12577597089994972210917890625) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8212270808552884432698673932058727 : Int) * 11941940261626950069065351168 + (12577597089994972210917890625 : Int) * 15285683534882496088403649495040000) * (15285683534882496088403649495040000 : Int) = (7887053466640679997276226067941273 : Int) * 15285683534882496088403649495040000 * 11941940261626950069065351168 := rfl
  have hBridge77 : ((q11EdgeS004G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E0AtanValue.hi)) = N3.frac (7887053466640679997276226067941273) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15285683534882496088403649495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (567322159693 : Int) * 15285683534882496088403649495040000 ≤ (7887053466588591781350656655897831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11897997368652895303631182135033856 rfl
  have hInt80 : (7887053466588591781350656655897831 : Int) * 1099511627776 < ((567322159693 : Int)+1) * 15285683534882496088403649495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3387686166229600784772467360006143 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E0AtanValue.lo))) = N3.frac (567322159693) 1099511627776 := root129_rdn_cert (567322159693 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15285683534882496088403649495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((567322159698 : Int)-1) * 15285683534882496088403649495040000 < (7887053466640679997276226067941273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8026862309393501645576756000718847 rfl
  have hInt84 : (7887053466640679997276226067941273 : Int) * 1099511627776 ≤ (567322159698 : Int) * 15285683534882496088403649495040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7258821225488994442826893494321152 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E0AtanValue.hi))) = N3.frac (567322159698) 1099511627776 := root129_rup_cert (567322159698 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082E0.g.lo = N3.frac (567322159693) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (567322159693 : Int) * 1099511627776 = (567322159693 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E0AtanValue.lo))) = q11EdgeS004G037082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082E0.g.hi = N3.frac (283661079849) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (567322159698 : Int) * 549755813888 = (283661079849 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082E0AtanValue.hi))) = q11EdgeS004G037082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082E0.l.lo = N3.frac (1499448166463) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1499448166463 : Int) * 2199023255552 = (1499448166463 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.lo) = q11EdgeS004G037082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082E0.l.hi = N3.frac (1499448166465) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1499448166465 : Int) * 2199023255552 = (1499448166465 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082E0LogValue.hi) = q11EdgeS004G037082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082E0.a.lo = N3.frac (1125420241395) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1125420241395 : Int) * 1099511627776 = (1125420241395 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G037082E0AtanValue.lo = q11EdgeS004G037082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082E0.a.hi = N3.frac (1125420241397) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1125420241397 : Int) * 1099511627776 = (1125420241397 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G037082E0AtanValue.hi = q11EdgeS004G037082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082E0_exact : edge (q11EdgeS004G037082X) q11EdgeS004G037082Y = q11EdgeS004G037082E0 := by
  rw [q11EdgeS004G037082E0U_exact]
  exact q11EdgeS004G037082E0AtU_exact

end Li2Lean.P0.Q11Data
end
