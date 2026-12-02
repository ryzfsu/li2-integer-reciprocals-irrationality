/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G017.Coordinates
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
def q11EdgeS004G017082E2U : Rat := ((35893450414853062561 : Rat) / 354871197835153445000)
def q11EdgeS004G017082E2LogArgument : Rat := ((70725464334973572027769564416240979878721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082E2AtanArgument : Rat := ((35893450414853062561 : Rat) / 263509249462500000000)
theorem q11EdgeS004G017082E2U_exact : q11EdgeS004G017082X - 2 = q11EdgeS004G017082E2U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 1 - (2 : Int) * 354871197835153445000) * (354871197835153445000 : Int) = (35893450414853062561 : Int) * 354871197835153445000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082X - (2 : Rat)) = N3.frac (35893450414853062561) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082E2U = N3.frac (35893450414853062561) (354871197835153445000) := rfl
  have hInt9 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35893450414853062561 : Int) * 354871197835153445000 = (35893450414853062561 : Int) * 354871197835153445000 := rfl
  have hBridge12 : (q11EdgeS004G017082X - (2 : Rat)) = q11EdgeS004G017082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082E2LogArgument_exact : q11EdgeS004G017082E2U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082E2LogArgument := by
  have hBridge1 : q11EdgeS004G017082E2U = N3.frac (35893450414853062561) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35893450414853062561 : Int) * (35893450414853062561 : Int) * (125933567052956615109128606695368025000000 : Int) = (1288339782683515488863314416240979878721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082E2U * q11EdgeS004G017082E2U) = N3.frac (1288339782683515488863314416240979878721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2U ^ 2) = (q11EdgeS004G017082E2U * q11EdgeS004G017082E2U) := pow_two q11EdgeS004G017082E2U
  have hBridge8 : (q11EdgeS004G017082E2U ^ 2) = N3.frac (1288339782683515488863314416240979878721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt10 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52701849892500000 : Int) * (52701849892500000 : Int) * (5037342682118264604365144267814721 : Int) = (2777484982091602261556250000000000 : Int) * 70974239567030689 * 70974239567030689 := rfl
  have hBridge14 : (q11EdgeS004G017082Y * q11EdgeS004G017082Y) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G017082Y ^ 2) = (q11EdgeS004G017082Y * q11EdgeS004G017082Y) := pow_two q11EdgeS004G017082Y
  have hBridge16 : (q11EdgeS004G017082Y ^ 2) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := hBridge15.trans hBridge14
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1288339782683515488863314416240979878721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (70725464334973572027769564416240979878721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082E2U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (70725464334973572027769564416240979878721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082E2LogArgument = N3.frac (70725464334973572027769564416240979878721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70725464334973572027769564416240979878721 : Int) * 125933567052956615109128606695368025000000 = (70725464334973572027769564416240979878721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082E2U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082E2AtanArgument_exact : q11EdgeS004G017082E2U / q11EdgeS004G017082Y = q11EdgeS004G017082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G017082E2U = N3.frac (35893450414853062561) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35893450414853062561 : Int) * 70974239567030689 * (263509249462500000000 : Int) = (35893450414853062561 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082E2U / q11EdgeS004G017082Y) = N3.frac (35893450414853062561) (263509249462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082E2AtanArgument = N3.frac (35893450414853062561) (263509249462500000000) := rfl
  have hInt10 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35893450414853062561 : Int) * 263509249462500000000 = (35893450414853062561 : Int) * 263509249462500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082E2U / q11EdgeS004G017082Y) = q11EdgeS004G017082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082E2LogK : Int := -1
def q11EdgeS004G017082E2LogDown : Rat := ((1234991944339 : Rat) / 1099511627776)
def q11EdgeS004G017082E2LogUp : Rat := ((308747986085 : Rat) / 274877906944)
def q11EdgeS004G017082E2LogY : Rat := ((135480316563 : Rat) / 2334503572115)
theorem q11EdgeS004G017082E2LogK_exact : logRed q11EdgeS004G017082E2LogArgument = q11EdgeS004G017082E2LogK := by
  have hBridge1 : q11EdgeS004G017082E2LogArgument = N3.frac (70725464334973572027769564416240979878721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-35706471269294954683369711537902724528319 : Int) * 70725464334973572027769564416240979878721 + (20053086872559841373848189049394344141142 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082E2LogArgument.num = (70725464334973572027769564416240979878721 : Int) ∧ q11EdgeS004G017082E2LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (-35706471269294954683369711537902724528319) (20053086872559841373848189049394344141142) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 70725464334973572027769564416240979878721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (70725464334973572027769564416240979878721 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 70725464334973572027769564416240979878721 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 125933567052956615109128606695368025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (125933567052956615109128606695368025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 125933567052956615109128606695368025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62966783526478307554564303347684012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70725464334973572027769564416240979878721 : Int) * 2 * (62966783526478307554564303347684012500000 : Int) = (70725464334973572027769564416240979878721 : Int) * 125933567052956615109128606695368025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G017082E2LogArgument / pow2z (-1 : Int)) = N3.frac (70725464334973572027769564416240979878721) (62966783526478307554564303347684012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (62966783526478307554564303347684012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62966783526478307554564303347684012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (70725464334973572027769564416240979878721 : Int) * 3 ≤ (4 : Int) * 62966783526478307554564303347684012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39690741100992514134948520142013110363837 rfl
  have hBridge43 : (q11EdgeS004G017082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (62966783526478307554564303347684012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62966783526478307554564303347684012499999 rfl
  have hInt46 : (2 : Int) * 62966783526478307554564303347684012500000 ≤ (70725464334973572027769564416240979878721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86242825951964100974180086553354914636163 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (135 : Int) - 136 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G017082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 70725464334973572027769564416240979878721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G017082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G017082E2LogDown_exact : rdn (q11EdgeS004G017082E2LogArgument / pow2z q11EdgeS004G017082E2LogK) = q11EdgeS004G017082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G017082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G017082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G017082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G017082E2LogArgument = N3.frac (70725464334973572027769564416240979878721) (125933567052956615109128606695368025000000) := rfl
  have hInt11 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62966783526478307554564303347684012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (70725464334973572027769564416240979878721 : Int) * 2 * (62966783526478307554564303347684012500000 : Int) = (70725464334973572027769564416240979878721 : Int) * 125933567052956615109128606695368025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082E2LogArgument / pow2z q11EdgeS004G017082E2LogK) = N3.frac (70725464334973572027769564416240979878721) (62966783526478307554564303347684012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (62966783526478307554564303347684012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1234991944339 : Int) * 62966783526478307554564303347684012500000 ≤ (70725464334973572027769564416240979878721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21865370076693520572321667569609537454496 rfl
  have hInt19 : (70725464334973572027769564416240979878721 : Int) * 1099511627776 < ((1234991944339 : Int)+1) * 62966783526478307554564303347684012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41101413449784786982242635778074475045503 rfl
  have hBridge20 : (rdn (q11EdgeS004G017082E2LogArgument / pow2z q11EdgeS004G017082E2LogK)) = N3.frac (1234991944339) 1099511627776 := root129_rdn_cert (1234991944339 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G017082E2LogDown = N3.frac (1234991944339) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1234991944339 : Int) * 1099511627776 = (1234991944339 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G017082E2LogArgument / pow2z q11EdgeS004G017082E2LogK)) = q11EdgeS004G017082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G017082E2LogUp_exact : rup (q11EdgeS004G017082E2LogArgument / pow2z q11EdgeS004G017082E2LogK) = q11EdgeS004G017082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G017082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G017082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G017082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G017082E2LogArgument = N3.frac (70725464334973572027769564416240979878721) (125933567052956615109128606695368025000000) := rfl
  have hInt18 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62966783526478307554564303347684012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70725464334973572027769564416240979878721 : Int) * 2 * (62966783526478307554564303347684012500000 : Int) = (70725464334973572027769564416240979878721 : Int) * 125933567052956615109128606695368025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G017082E2LogArgument / pow2z q11EdgeS004G017082E2LogK) = N3.frac (70725464334973572027769564416240979878721) (62966783526478307554564303347684012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (62966783526478307554564303347684012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1234991944340 : Int)-1) * 62966783526478307554564303347684012500000 < (70725464334973572027769564416240979878721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21865370076693520572321667569609537454495 rfl
  have hInt26 : (70725464334973572027769564416240979878721 : Int) * 1099511627776 ≤ (1234991944340 : Int) * 62966783526478307554564303347684012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41101413449784786982242635778074475045504 rfl
  have hBridge27 : (rup (q11EdgeS004G017082E2LogArgument / pow2z q11EdgeS004G017082E2LogK)) = N3.frac (1234991944340) 1099511627776 := root129_rup_cert (1234991944340 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G017082E2LogUp = N3.frac (308747986085) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1234991944340 : Int) * 274877906944 = (308747986085 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G017082E2LogArgument / pow2z q11EdgeS004G017082E2LogK)) = q11EdgeS004G017082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G017082E2LogY_exact : logCoordinate q11EdgeS004G017082E2LogDown = q11EdgeS004G017082E2LogY := by
  have hBridge1 : q11EdgeS004G017082E2LogDown = N3.frac (1234991944339) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1234991944339 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (135480316563 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082E2LogDown - (1 : Rat)) = N3.frac (135480316563) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1234991944339 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2334503572115 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082E2LogDown + (1 : Rat)) = N3.frac (2334503572115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135480316563 : Int) * 1099511627776 * (2334503572115 : Int) = (135480316563 : Int) * 1099511627776 * (2334503572115 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082E2LogDown - (1 : Rat)) / (q11EdgeS004G017082E2LogDown + (1 : Rat))) = N3.frac (135480316563) (2334503572115) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082E2LogDown = ((q11EdgeS004G017082E2LogDown - (1 : Rat)) / (q11EdgeS004G017082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082E2LogDown = N3.frac (135480316563) (2334503572115) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt23 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135480316563 : Int) * 2334503572115 = (135480316563 : Int) * 2334503572115 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082E2LogDown = q11EdgeS004G017082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082E2LogH0 : Rat := ((370616221718595202693376913309062199655104282148677437435212560725349727213206494432852415464017536376949090839722761634367868 : Rat) / 370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125)
def q11EdgeS004G017082E2LogH1 : Rat := ((68065321328617602391450244404254610238440096781393152600124912502953509759280614983271743338886982541 : Rat) / 203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375)
def q11EdgeS004G017082E2LogH2 : Rat := ((2498815712018719241870453047590454332620580050581422595485593556263931025888 : Rat) / 12464015544579597683492113529175394612665233609758144088012235736257403953125)
def q11EdgeS004G017082E2LogH3 : Rat := ((327574533446139705299707683712529264943358642517927 : Rat) / 2287014385520112881107584816865398737713434441348125)
def q11EdgeS004G017082E2LogH4 : Rat := ((60114170455978741290502196 : Rat) / 539540785893551805551749275)
def q11EdgeS004G017082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082E2LogP1 : Rat := ((18354916176010692132969 : Rat) / 5449906928217695005573225)
def q11EdgeS004G017082E2LogP2 : Rat := ((336902947828378969384777396334795426776754961 : Rat) / 29701485526235232222176426193057126463810836900625)
def q11EdgeS004G017082E2LogP3 : Rat := ((6183825366840799428134688497877084910641560420391659303121342409209 : Rat) / 161870331747786982902494980898381748216431605321534338805353710860485765625)
def q11EdgeS004G017082E2LogP4 : Rat := ((113503596255451441723320280447345122735120988564210910645455290237952604734565041438111521 : Rat) / 882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625)
def q11EdgeS004G017082E2LogP5 : Rat := ((2083348994944572291413515709317860004492294981169663397057989179124552939342570742316645328068298979366782835849 : Rat) / 4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625)
def q11EdgeS004G017082E2LogP6 : Rat := ((38239696167583747619542105273713128849086854728689228642409433786136534528814261402612251604034786376133371391404999422926644408005681 : Rat) / 26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625)
theorem q11EdgeS004G017082E2LogH6_exact : hsum (q11EdgeS004G017082E2LogY ^ 2) 6 0 = q11EdgeS004G017082E2LogH6 := by
  have hBridge1 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt2 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge6 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge8 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082E2LogH5_exact : hsum (q11EdgeS004G017082E2LogY ^ 2) 5 1 = q11EdgeS004G017082E2LogH5 := by
  have hBridge1 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt2 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge6 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge8 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18354916176010692132969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5449906928217695005573225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH6)) = q11EdgeS004G017082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 5 0 q11EdgeS004G017082E2LogH6 q11EdgeS004G017082E2LogH5 q11EdgeS004G017082E2LogH6_exact hBridge32
theorem q11EdgeS004G017082E2LogH4_exact : hsum (q11EdgeS004G017082E2LogY ^ 2) 4 2 = q11EdgeS004G017082E2LogH4 := by
  have hBridge1 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt2 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge6 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge8 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E2LogH4 = N3.frac (60114170455978741290502196) (539540785893551805551749275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59948976210394645061305475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18354916176010692132969 : Int) * (1 : Int) * (59948976210394645061305475 : Int) = (18354916176010692132969 : Int) * 5449906928217695005573225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH5) = N3.frac (18354916176010692132969) (59948976210394645061305475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59948976210394645061305475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (539540785893551805551749275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59948976210394645061305475 + (18354916176010692132969 : Int) * 9) * (539540785893551805551749275 : Int) = (60114170455978741290502196 : Int) * 9 * 59948976210394645061305475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH5)) = N3.frac (60114170455978741290502196) (539540785893551805551749275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (539540785893551805551749275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (539540785893551805551749275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60114170455978741290502196 : Int) * 539540785893551805551749275 = (60114170455978741290502196 : Int) * 539540785893551805551749275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH5)) = q11EdgeS004G017082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 4 1 q11EdgeS004G017082E2LogH5 q11EdgeS004G017082E2LogH4 q11EdgeS004G017082E2LogH5_exact hBridge32
theorem q11EdgeS004G017082E2LogH3_exact : hsum (q11EdgeS004G017082E2LogY ^ 2) 3 3 = q11EdgeS004G017082E2LogH3 := by
  have hBridge1 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt2 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge6 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge8 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E2LogH3 = N3.frac (327574533446139705299707683712529264943358642517927) (2287014385520112881107584816865398737713434441348125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E2LogH4 = N3.frac (60114170455978741290502196) (539540785893551805551749275) := rfl
  have hInt19 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (539540785893551805551749275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326716340788587554443940688123628391101919205906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18354916176010692132969 : Int) * (60114170455978741290502196 : Int) * (326716340788587554443940688123628391101919205906875 : Int) = (122598951078878693680999369842981977348490944436 : Int) * 5449906928217695005573225 * 539540785893551805551749275 := rfl
  have hBridge23 : ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH4) = N3.frac (122598951078878693680999369842981977348490944436) (326716340788587554443940688123628391101919205906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326716340788587554443940688123628391101919205906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2287014385520112881107584816865398737713434441348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326716340788587554443940688123628391101919205906875 + (122598951078878693680999369842981977348490944436 : Int) * 7) * (2287014385520112881107584816865398737713434441348125 : Int) = (327574533446139705299707683712529264943358642517927 : Int) * 7 * 326716340788587554443940688123628391101919205906875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH4)) = N3.frac (327574533446139705299707683712529264943358642517927) (2287014385520112881107584816865398737713434441348125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2287014385520112881107584816865398737713434441348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2287014385520112881107584816865398737713434441348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327574533446139705299707683712529264943358642517927 : Int) * 2287014385520112881107584816865398737713434441348125 = (327574533446139705299707683712529264943358642517927 : Int) * 2287014385520112881107584816865398737713434441348125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH4)) = q11EdgeS004G017082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 3 2 q11EdgeS004G017082E2LogH4 q11EdgeS004G017082E2LogH3 q11EdgeS004G017082E2LogH4_exact hBridge32
theorem q11EdgeS004G017082E2LogH2_exact : hsum (q11EdgeS004G017082E2LogY ^ 2) 2 4 = q11EdgeS004G017082E2LogH2 := by
  have hBridge1 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt2 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge6 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge8 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E2LogH2 = N3.frac (2498815712018719241870453047590454332620580050581422595485593556263931025888) (12464015544579597683492113529175394612665233609758144088012235736257403953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E2LogH3 = N3.frac (327574533446139705299707683712529264943358642517927) (2287014385520112881107584816865398737713434441348125) := rfl
  have hInt19 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2287014385520112881107584816865398737713434441348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12464015544579597683492113529175394612665233609758144088012235736257403953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18354916176010692132969 : Int) * (327574533446139705299707683712529264943358642517927 : Int) * (12464015544579597683492113529175394612665233609758144088012235736257403953125 : Int) = (6012603102799705172030341755375410087533328629793777883146409012450235263 : Int) * 5449906928217695005573225 * 2287014385520112881107584816865398737713434441348125 := rfl
  have hBridge23 : ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH3) = N3.frac (6012603102799705172030341755375410087533328629793777883146409012450235263) (12464015544579597683492113529175394612665233609758144088012235736257403953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12464015544579597683492113529175394612665233609758144088012235736257403953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12464015544579597683492113529175394612665233609758144088012235736257403953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12464015544579597683492113529175394612665233609758144088012235736257403953125 + (6012603102799705172030341755375410087533328629793777883146409012450235263 : Int) * 5) * (12464015544579597683492113529175394612665233609758144088012235736257403953125 : Int) = (2498815712018719241870453047590454332620580050581422595485593556263931025888 : Int) * 5 * 12464015544579597683492113529175394612665233609758144088012235736257403953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH3)) = N3.frac (2498815712018719241870453047590454332620580050581422595485593556263931025888) (12464015544579597683492113529175394612665233609758144088012235736257403953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12464015544579597683492113529175394612665233609758144088012235736257403953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12464015544579597683492113529175394612665233609758144088012235736257403953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2498815712018719241870453047590454332620580050581422595485593556263931025888 : Int) * 12464015544579597683492113529175394612665233609758144088012235736257403953125 = (2498815712018719241870453047590454332620580050581422595485593556263931025888 : Int) * 12464015544579597683492113529175394612665233609758144088012235736257403953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH3)) = q11EdgeS004G017082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 2 3 q11EdgeS004G017082E2LogH3 q11EdgeS004G017082E2LogH2 q11EdgeS004G017082E2LogH3_exact hBridge32
theorem q11EdgeS004G017082E2LogH1_exact : hsum (q11EdgeS004G017082E2LogY ^ 2) 1 5 = q11EdgeS004G017082E2LogH1 := by
  have hBridge1 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt2 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge6 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge8 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E2LogH1 = N3.frac (68065321328617602391450244404254610238440096781393152600124912502953509759280614983271743338886982541) (203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E2LogH2 = N3.frac (2498815712018719241870453047590454332620580050581422595485593556263931025888) (12464015544579597683492113529175394612665233609758144088012235736257403953125) := rfl
  have hInt19 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12464015544579597683492113529175394612665233609758144088012235736257403953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67927724669817396196158439307162957181012305148402054540527621049782562838947072814778717021655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18354916176010692132969 : Int) * (2498815712018719241870453047590454332620580050581422595485593556263931025888 : Int) * (67927724669817396196158439307162957181012305148402054540527621049782562838947072814778717021655078125 : Int) = (45865552933402065097268365697217685809263877663699353199097151056982306777847389497675439077301472 : Int) * 5449906928217695005573225 * 12464015544579597683492113529175394612665233609758144088012235736257403953125 := rfl
  have hBridge23 : ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH2) = N3.frac (45865552933402065097268365697217685809263877663699353199097151056982306777847389497675439077301472) (67927724669817396196158439307162957181012305148402054540527621049782562838947072814778717021655078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67927724669817396196158439307162957181012305148402054540527621049782562838947072814778717021655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67927724669817396196158439307162957181012305148402054540527621049782562838947072814778717021655078125 + (45865552933402065097268365697217685809263877663699353199097151056982306777847389497675439077301472 : Int) * 3) * (203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375 : Int) = (68065321328617602391450244404254610238440096781393152600124912502953509759280614983271743338886982541 : Int) * 3 * 67927724669817396196158439307162957181012305148402054540527621049782562838947072814778717021655078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH2)) = N3.frac (68065321328617602391450244404254610238440096781393152600124912502953509759280614983271743338886982541) (203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68065321328617602391450244404254610238440096781393152600124912502953509759280614983271743338886982541 : Int) * 203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375 = (68065321328617602391450244404254610238440096781393152600124912502953509759280614983271743338886982541 : Int) * 203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH2)) = q11EdgeS004G017082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 1 4 q11EdgeS004G017082E2LogH2 q11EdgeS004G017082E2LogH1 q11EdgeS004G017082E2LogH2_exact hBridge32
theorem q11EdgeS004G017082E2LogH0_exact : hsum (q11EdgeS004G017082E2LogY ^ 2) 0 6 = q11EdgeS004G017082E2LogH0 := by
  have hBridge1 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt2 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge6 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge8 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082E2LogH0 = N3.frac (370616221718595202693376913309062199655104282148677437435212560725349727213206494432852415464017536376949090839722761634367868) (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082E2LogH1 = N3.frac (68065321328617602391450244404254610238440096781393152600124912502953509759280614983271743338886982541) (203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375) := rfl
  have hInt19 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18354916176010692132969 : Int) * (68065321328617602391450244404254610238440096781393152600124912502953509759280614983271743338886982541 : Int) * (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 : Int) = (416444422493336268439796555421509929030012395967266460928532366877904222569028231870417986243947386956023434287263851164743 : Int) * 5449906928217695005573225 * 203783174009452188588475317921488871543036915445206163621582863149347688516841218444336151064965234375 := rfl
  have hBridge23 : ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH1) = N3.frac (416444422493336268439796555421509929030012395967266460928532366877904222569028231870417986243947386956023434287263851164743) (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 + (416444422493336268439796555421509929030012395967266460928532366877904222569028231870417986243947386956023434287263851164743 : Int) * 1) * (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 : Int) = (370616221718595202693376913309062199655104282148677437435212560725349727213206494432852415464017536376949090839722761634367868 : Int) * 1 * 370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH1)) = N3.frac (370616221718595202693376913309062199655104282148677437435212560725349727213206494432852415464017536376949090839722761634367868) (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (370616221718595202693376913309062199655104282148677437435212560725349727213206494432852415464017536376949090839722761634367868 : Int) * 370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 = (370616221718595202693376913309062199655104282148677437435212560725349727213206494432852415464017536376949090839722761634367868 : Int) * 370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082E2LogY ^ 2) * q11EdgeS004G017082E2LogH1)) = q11EdgeS004G017082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 0 5 q11EdgeS004G017082E2LogH1 q11EdgeS004G017082E2LogH0 q11EdgeS004G017082E2LogH1_exact hBridge32
theorem q11EdgeS004G017082E2LogP0_exact : (q11EdgeS004G017082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082E2LogP0 := by
  have hBridge1 : q11EdgeS004G017082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082E2LogP1_exact : (q11EdgeS004G017082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082E2LogP1 := by
  have hBridge1 : q11EdgeS004G017082E2LogP1 = N3.frac (18354916176010692132969) (5449906928217695005573225) := rfl
  have hBridge2 : q11EdgeS004G017082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt4 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge8 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge10 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18354916176010692132969 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 1 * 5449906928217695005573225 := rfl
  have hBridge15 : (q11EdgeS004G017082E2LogP0 * (q11EdgeS004G017082E2LogY ^ 2)) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18354916176010692132969 : Int) * 5449906928217695005573225 = (18354916176010692132969 : Int) * 5449906928217695005573225 := rfl
  have hBridge19 : (q11EdgeS004G017082E2LogP0 * (q11EdgeS004G017082E2LogY ^ 2)) = q11EdgeS004G017082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 0 q11EdgeS004G017082E2LogP0 q11EdgeS004G017082E2LogP1 q11EdgeS004G017082E2LogP0_exact hBridge19
theorem q11EdgeS004G017082E2LogP2_exact : (q11EdgeS004G017082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082E2LogP2 := by
  have hBridge1 : q11EdgeS004G017082E2LogP2 = N3.frac (336902947828378969384777396334795426776754961) (29701485526235232222176426193057126463810836900625) := rfl
  have hBridge2 : q11EdgeS004G017082E2LogP1 = N3.frac (18354916176010692132969) (5449906928217695005573225) := rfl
  have hBridge3 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt4 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge8 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge10 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge9.trans hBridge8
  have hInt11 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29701485526235232222176426193057126463810836900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18354916176010692132969 : Int) * (18354916176010692132969 : Int) * (29701485526235232222176426193057126463810836900625 : Int) = (336902947828378969384777396334795426776754961 : Int) * 5449906928217695005573225 * 5449906928217695005573225 := rfl
  have hBridge15 : (q11EdgeS004G017082E2LogP1 * (q11EdgeS004G017082E2LogY ^ 2)) = N3.frac (336902947828378969384777396334795426776754961) (29701485526235232222176426193057126463810836900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29701485526235232222176426193057126463810836900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29701485526235232222176426193057126463810836900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (336902947828378969384777396334795426776754961 : Int) * 29701485526235232222176426193057126463810836900625 = (336902947828378969384777396334795426776754961 : Int) * 29701485526235232222176426193057126463810836900625 := rfl
  have hBridge19 : (q11EdgeS004G017082E2LogP1 * (q11EdgeS004G017082E2LogY ^ 2)) = q11EdgeS004G017082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 1 q11EdgeS004G017082E2LogP1 q11EdgeS004G017082E2LogP2 q11EdgeS004G017082E2LogP1_exact hBridge19
theorem q11EdgeS004G017082E2LogP3_exact : (q11EdgeS004G017082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082E2LogP3 := by
  have hBridge1 : q11EdgeS004G017082E2LogP3 = N3.frac (6183825366840799428134688497877084910641560420391659303121342409209) (161870331747786982902494980898381748216431605321534338805353710860485765625) := rfl
  have hBridge2 : q11EdgeS004G017082E2LogP2 = N3.frac (336902947828378969384777396334795426776754961) (29701485526235232222176426193057126463810836900625) := rfl
  have hBridge3 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt4 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge8 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge10 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge9.trans hBridge8
  have hInt11 : (29701485526235232222176426193057126463810836900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161870331747786982902494980898381748216431605321534338805353710860485765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (336902947828378969384777396334795426776754961 : Int) * (18354916176010692132969 : Int) * (161870331747786982902494980898381748216431605321534338805353710860485765625 : Int) = (6183825366840799428134688497877084910641560420391659303121342409209 : Int) * 29701485526235232222176426193057126463810836900625 * 5449906928217695005573225 := rfl
  have hBridge15 : (q11EdgeS004G017082E2LogP2 * (q11EdgeS004G017082E2LogY ^ 2)) = N3.frac (6183825366840799428134688497877084910641560420391659303121342409209) (161870331747786982902494980898381748216431605321534338805353710860485765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161870331747786982902494980898381748216431605321534338805353710860485765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161870331747786982902494980898381748216431605321534338805353710860485765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6183825366840799428134688497877084910641560420391659303121342409209 : Int) * 161870331747786982902494980898381748216431605321534338805353710860485765625 = (6183825366840799428134688497877084910641560420391659303121342409209 : Int) * 161870331747786982902494980898381748216431605321534338805353710860485765625 := rfl
  have hBridge19 : (q11EdgeS004G017082E2LogP2 * (q11EdgeS004G017082E2LogY ^ 2)) = q11EdgeS004G017082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 2 q11EdgeS004G017082E2LogP2 q11EdgeS004G017082E2LogP3 q11EdgeS004G017082E2LogP2_exact hBridge19
theorem q11EdgeS004G017082E2LogP4_exact : (q11EdgeS004G017082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082E2LogP4 := by
  have hBridge1 : q11EdgeS004G017082E2LogP4 = N3.frac (113503596255451441723320280447345122735120988564210910645455290237952604734565041438111521) (882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625) := rfl
  have hBridge2 : q11EdgeS004G017082E2LogP3 = N3.frac (6183825366840799428134688497877084910641560420391659303121342409209) (161870331747786982902494980898381748216431605321534338805353710860485765625) := rfl
  have hBridge3 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt4 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge8 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge10 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge9.trans hBridge8
  have hInt11 : (161870331747786982902494980898381748216431605321534338805353710860485765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6183825366840799428134688497877084910641560420391659303121342409209 : Int) * (18354916176010692132969 : Int) * (882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625 : Int) = (113503596255451441723320280447345122735120988564210910645455290237952604734565041438111521 : Int) * 161870331747786982902494980898381748216431605321534338805353710860485765625 * 5449906928217695005573225 := rfl
  have hBridge15 : (q11EdgeS004G017082E2LogP3 * (q11EdgeS004G017082E2LogY ^ 2)) = N3.frac (113503596255451441723320280447345122735120988564210910645455290237952604734565041438111521) (882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113503596255451441723320280447345122735120988564210910645455290237952604734565041438111521 : Int) * 882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625 = (113503596255451441723320280447345122735120988564210910645455290237952604734565041438111521 : Int) * 882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625 := rfl
  have hBridge19 : (q11EdgeS004G017082E2LogP3 * (q11EdgeS004G017082E2LogY ^ 2)) = q11EdgeS004G017082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 3 q11EdgeS004G017082E2LogP3 q11EdgeS004G017082E2LogP4 q11EdgeS004G017082E2LogP3_exact hBridge19
theorem q11EdgeS004G017082E2LogP5_exact : (q11EdgeS004G017082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082E2LogP5 := by
  have hBridge1 : q11EdgeS004G017082E2LogP5 = N3.frac (2083348994944572291413515709317860004492294981169663397057989179124552939342570742316645328068298979366782835849) (4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625) := rfl
  have hBridge2 : q11EdgeS004G017082E2LogP4 = N3.frac (113503596255451441723320280447345122735120988564210910645455290237952604734565041438111521) (882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625) := rfl
  have hBridge3 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt4 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge8 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge10 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge9.trans hBridge8
  have hInt11 : (882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113503596255451441723320280447345122735120988564210910645455290237952604734565041438111521 : Int) * (18354916176010692132969 : Int) * (4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625 : Int) = (2083348994944572291413515709317860004492294981169663397057989179124552939342570742316645328068298979366782835849 : Int) * 882178242465160989560499211781337106246913053875351357669189883763409906999312633958165156125390625 * 5449906928217695005573225 := rfl
  have hBridge15 : (q11EdgeS004G017082E2LogP4 * (q11EdgeS004G017082E2LogY ^ 2)) = N3.frac (2083348994944572291413515709317860004492294981169663397057989179124552939342570742316645328068298979366782835849) (4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2083348994944572291413515709317860004492294981169663397057989179124552939342570742316645328068298979366782835849 : Int) * 4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625 = (2083348994944572291413515709317860004492294981169663397057989179124552939342570742316645328068298979366782835849 : Int) * 4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625 := rfl
  have hBridge19 : (q11EdgeS004G017082E2LogP4 * (q11EdgeS004G017082E2LogY ^ 2)) = q11EdgeS004G017082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 4 q11EdgeS004G017082E2LogP4 q11EdgeS004G017082E2LogP5 q11EdgeS004G017082E2LogP4_exact hBridge19
theorem q11EdgeS004G017082E2LogP6_exact : (q11EdgeS004G017082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082E2LogP6 := by
  have hBridge1 : q11EdgeS004G017082E2LogP6 = N3.frac (38239696167583747619542105273713128849086854728689228642409433786136534528814261402612251604034786376133371391404999422926644408005681) (26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625) := rfl
  have hBridge2 : q11EdgeS004G017082E2LogP5 = N3.frac (2083348994944572291413515709317860004492294981169663397057989179124552939342570742316645328068298979366782835849) (4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625) := rfl
  have hBridge3 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hInt4 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge8 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge10 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge9.trans hBridge8
  have hInt11 : (4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2083348994944572291413515709317860004492294981169663397057989179124552939342570742316645328068298979366782835849 : Int) * (18354916176010692132969 : Int) * (26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625 : Int) = (38239696167583747619542105273713128849086854728689228642409433786136534528814261402612251604034786376133371391404999422926644408005681 : Int) * 4807789315533790473051131386410918048390574931853378843821870498161971727151135924688077889321734921947961914356305166015625 * 5449906928217695005573225 := rfl
  have hBridge15 : (q11EdgeS004G017082E2LogP5 * (q11EdgeS004G017082E2LogY ^ 2)) = N3.frac (38239696167583747619542105273713128849086854728689228642409433786136534528814261402612251604034786376133371391404999422926644408005681) (26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38239696167583747619542105273713128849086854728689228642409433786136534528814261402612251604034786376133371391404999422926644408005681 : Int) * 26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625 = (38239696167583747619542105273713128849086854728689228642409433786136534528814261402612251604034786376133371391404999422926644408005681 : Int) * 26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625 := rfl
  have hBridge19 : (q11EdgeS004G017082E2LogP5 * (q11EdgeS004G017082E2LogY ^ 2)) = q11EdgeS004G017082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2LogY ^ 2) 5 q11EdgeS004G017082E2LogP5 q11EdgeS004G017082E2LogP6 q11EdgeS004G017082E2LogP5_exact hBridge19
def q11EdgeS004G017082E2LogPositive : QI := ⟨((-634361957963 : Rat) / 1099511627776), ((-634361957961 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082E2LogPositive_exact : logPos q11EdgeS004G017082E2LogArgument q11EdgeS004G017082E2LogK = q11EdgeS004G017082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082E2LogArgument q11EdgeS004G017082E2LogK q11EdgeS004G017082E2LogDown q11EdgeS004G017082E2LogUp q11EdgeS004G017082E2LogY q11EdgeS004G017082E2LogH0 q11EdgeS004G017082E2LogP6 q11EdgeS004G017082E2LogPositive
    q11EdgeS004G017082E2LogDown_exact q11EdgeS004G017082E2LogUp_exact q11EdgeS004G017082E2LogY_exact q11EdgeS004G017082E2LogH0_exact q11EdgeS004G017082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E2LogDown = N3.frac (1234991944339) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082E2LogUp = N3.frac (308747986085) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G017082E2LogY = N3.frac (135480316563) (2334503572115) := rfl
  have hBridge7 : q11EdgeS004G017082E2LogH0 = N3.frac (370616221718595202693376913309062199655104282148677437435212560725349727213206494432852415464017536376949090839722761634367868) (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125) := rfl
  have hBridge8 : q11EdgeS004G017082E2LogP6 = N3.frac (38239696167583747619542105273713128849086854728689228642409433786136534528814261402612251604034786376133371391404999422926644408005681) (26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1234991944339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1234991944338 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2334503572115 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2334503572114 rfl
  have hInt15 : (0 : Int) * 2334503572115 ≤ (135480316563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135480316563 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G017082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (135480316563 : Int) * (370616221718595202693376913309062199655104282148677437435212560725349727213206494432852415464017536376949090839722761634367868 : Int) * (864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375 : Int) = (50211203041818273964551854438587554665930637564279689055498224530264241941730911660050342394124292364132430923100683241380750017035397684 : Int) * 2334503572115 * 370199777296101866424937116753640689726074269752710170974284028358471822990637466200981997477773588989993067405435497783203125 := rfl
  have hBridge21 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogH0) = N3.frac (50211203041818273964551854438587554665930637564279689055498224530264241941730911660050342394124292364132430923100683241380750017035397684) (864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (50211203041818273964551854438587554665930637564279689055498224530264241941730911660050342394124292364132430923100683241380750017035397684 : Int) * (864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375 : Int) = (100422406083636547929103708877175109331861275128559378110996449060528483883461823320100684788248584728264861846201366482761500034070795368 : Int) * 1 * 864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogH0)) = N3.frac (100422406083636547929103708877175109331861275128559378110996449060528483883461823320100684788248584728264861846201366482761500034070795368) (864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (61168672635246185997543058442023813256266682150698771813877663295325607509128496994474871206121826944273580179914448188597340297839801570022844616477762451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135480316563 : Int) * (38239696167583747619542105273713128849086854728689228642409433786136534528814261402612251604034786376133371391404999422926644408005681 : Int) * (61168672635246185997543058442023813256266682150698771813877663295325607509128496994474871206121826944273580179914448188597340297839801570022844616477762451171875 : Int) = (5180726142057184026309462107590126458923494932124810174521916816403365338703536179854940242456837386302628744015997099158934104323943393382394403 : Int) * 2334503572115 * 26202004300138614439021778366135782783099150096585232191184825307836090386897616021288163342195001002089344871079157864069970737004190343242431640625 := rfl
  have hBridge31 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) = N3.frac (5180726142057184026309462107590126458923494932124810174521916816403365338703536179854940242456837386302628744015997099158934104323943393382394403) (61168672635246185997543058442023813256266682150698771813877663295325607509128496994474871206121826944273580179914448188597340297839801570022844616477762451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2334503572115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (135480316563 : Int) * (135480316563 : Int) * (5449906928217695005573225 : Int) = (18354916176010692132969 : Int) * 2334503572115 * 2334503572115 := rfl
  have hBridge36 : (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) = N3.frac (18354916176010692132969) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G017082E2LogY ^ 2) = (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogY) := pow_two q11EdgeS004G017082E2LogY
  have hBridge38 : (q11EdgeS004G017082E2LogY ^ 2) = N3.frac (18354916176010692132969) (5449906928217695005573225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5449906928217695005573225 - (18354916176010692132969 : Int) * 1) * (5449906928217695005573225 : Int) = (5431552012041684313440256 : Int) * 1 * 5449906928217695005573225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2)) = N3.frac (5431552012041684313440256) (5449906928217695005573225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (61168672635246185997543058442023813256266682150698771813877663295325607509128496994474871206121826944273580179914448188597340297839801570022844616477762451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5449906928217695005573225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (60962660702637832466065532503554325880690922949125497147015636636385532151384386888456802530636932005189741610240238471318175186282718869857012967014400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5431552012041684313440256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5180726142057184026309462107590126458923494932124810174521916816403365338703536179854940242456837386302628744015997099158934104323943393382394403 : Int) * 5449906928217695005573225 * (60962660702637832466065532503554325880690922949125497147015636636385532151384386888456802530636932005189741610240238471318175186282718869857012967014400000000000 : Int) = (5180726142057184026309462107590126458923494932124810174521916816403365338703536179854940242456837386302628744015997099158934104323943393382394403 : Int) * 61168672635246185997543058442023813256266682150698771813877663295325607509128496994474871206121826944273580179914448188597340297839801570022844616477762451171875 * (5431552012041684313440256 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) / ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2))) = N3.frac (5180726142057184026309462107590126458923494932124810174521916816403365338703536179854940242456837386302628744015997099158934104323943393382394403) (60962660702637832466065532503554325880690922949125497147015636636385532151384386888456802530636932005189741610240238471318175186282718869857012967014400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (60962660702637832466065532503554325880690922949125497147015636636385532151384386888456802530636932005189741610240238471318175186282718869857012967014400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (30481330351318916233032766251777162940345461474562748573507818318192766075692193444228401265318466002594870805120119235659087593141359434928506483507200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5180726142057184026309462107590126458923494932124810174521916816403365338703536179854940242456837386302628744015997099158934104323943393382394403 : Int) * (30481330351318916233032766251777162940345461474562748573507818318192766075692193444228401265318466002594870805120119235659087593141359434928506483507200000000000 : Int) = (5180726142057184026309462107590126458923494932124810174521916816403365338703536179854940242456837386302628744015997099158934104323943393382394403 : Int) * 1 * 60962660702637832466065532503554325880690922949125497147015636636385532151384386888456802530636932005189741610240238471318175186282718869857012967014400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) / ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2)))) = N3.frac (5180726142057184026309462107590126458923494932124810174521916816403365338703536179854940242456837386302628744015997099158934104323943393382394403) (30481330351318916233032766251777162940345461474562748573507818318192766075692193444228401265318466002594870805120119235659087593141359434928506483507200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS004G017082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G017082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS004G017082E2LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge65 : (q11EdgeS004G017082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((308747986085 : Int) * 1099511627776 - (1234991944339 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G017082E2LogUp - q11EdgeS004G017082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1234991944339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1234991944339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1234991944339 : Int) = (1 : Int) * 1099511627776 * (1234991944339 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G017082E2LogUp - q11EdgeS004G017082E2LogDown) / q11EdgeS004G017082E2LogDown) = N3.frac (1) (1234991944339) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (30481330351318916233032766251777162940345461474562748573507818318192766075692193444228401265318466002594870805120119235659087593141359434928506483507200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2347062437051556549943523001386841546406600533541331640160102010500842987828298895205586897429521882199805051994249181145749744671884676489494999230054400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((100422406083636547929103708877175109331861275128559378110996449060528483883461823320100684788248584728264861846201366482761500034070795368 : Int) * 30481330351318916233032766251777162940345461474562748573507818318192766075692193444228401265318466002594870805120119235659087593141359434928506483507200000000000 - (5180726142057184026309462107590126458923494932124810174521916816403365338703536179854940242456837386302628744015997099158934104323943393382394403 : Int) * 864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375) * (2347062437051556549943523001386841546406600533541331640160102010500842987828298895205586897429521882199805051994249181145749744671884676489494999230054400000000000 : Int) = (272724760908821186700423391678508213582999522009282852910538938449032641169749695903212470263520420650002042543217378718995900500549197464826489592997976690398073 : Int) * 864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375 * 30481330351318916233032766251777162940345461474562748573507818318192766075692193444228401265318466002594870805120119235659087593141359434928506483507200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) / ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2))))) = N3.frac (272724760908821186700423391678508213582999522009282852910538938449032641169749695903212470263520420650002042543217378718995900500549197464826489592997976690398073) (2347062437051556549943523001386841546406600533541331640160102010500842987828298895205586897429521882199805051994249181145749744671884676489494999230054400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G017082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2347062437051556549943523001386841546406600533541331640160102010500842987828298895205586897429521882199805051994249181145749744671884676489494999230054400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((272724760908821186700423391678508213582999522009282852910538938449032641169749695903212470263520420650002042543217378718995900500549197464826489592997976690398073 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 2347062437051556549943523001386841546406600533541331640160102010500842987828298895205586897429521882199805051994249181145749744671884676489494999230054400000000000) * (22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000 : Int) = (-13223974120425970244547438632564137215352830117361016881860696788898035339790511908935625397140447585435012548559779333473526754860719373681369441499409270377250095439183 : Int) * 2347062437051556549943523001386841546406600533541331640160102010500842987828298895205586897429521882199805051994249181145749744671884676489494999230054400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) / ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2))))) + ((q11EdgeS004G017082E2LogK : Rat) * L2.hi)) = N3.frac (-13223974120425970244547438632564137215352830117361016881860696788898035339790511908935625397140447585435012548559779333473526754860719373681369441499409270377250095439183) (22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (30481330351318916233032766251777162940345461474562748573507818318192766075692193444228401265318466002594870805120119235659087593141359434928506483507200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((100422406083636547929103708877175109331861275128559378110996449060528483883461823320100684788248584728264861846201366482761500034070795368 : Int) * 30481330351318916233032766251777162940345461474562748573507818318192766075692193444228401265318466002594870805120119235659087593141359434928506483507200000000000 + (5180726142057184026309462107590126458923494932124810174521916816403365338703536179854940242456837386302628744015997099158934104323943393382394403 : Int) * 864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375) * (469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000 : Int) = (54544952181764396906449853696969653048032818177751505425751697133959903508987884404294926121618423662159876179234973864764495792820493588135711096056111515827227 : Int) * 864232702493927283233934283575623002596732763593491991841758454007444430494219147047145051632670363814342650847075144542110859159130859375 * 30481330351318916233032766251777162940345461474562748573507818318192766075692193444228401265318466002594870805120119235659087593141359434928506483507200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) / ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2))))) = N3.frac (54544952181764396906449853696969653048032818177751505425751697133959903508987884404294926121618423662159876179234973864764495792820493588135711096056111515827227) (469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1234991944339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((54544952181764396906449853696969653048032818177751505425751697133959903508987884404294926121618423662159876179234973864764495792820493588135711096056111515827227 : Int) * 1234991944339 + (1 : Int) * 469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000) * (469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000 : Int) = (54544952182144490468648393505747061239046756429422882352070877682403884448978258186772751796229572765973564562490630671279811959790128305308951835978031515827227 : Int) * 469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000 * 1234991944339 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) / ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2))))) + ((q11EdgeS004G017082E2LogUp - q11EdgeS004G017082E2LogDown) / q11EdgeS004G017082E2LogDown)) = N3.frac (54544952182144490468648393505747061239046756429422882352070877682403884448978258186772751796229572765973564562490630671279811959790128305308951835978031515827227) (469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G017082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((54544952182144490468648393505747061239046756429422882352070877682403884448978258186772751796229572765973564562490630671279811959790128305308951835978031515827227 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000) * (22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000 : Int) = (-13223974120407403197231367946164931657128437703892087190491340827017877989055143773768124110954356354233143728572813547149279056126386431856525502714603942591824734118577 : Int) * 469412487410311309988704600277368309281320106708266328032020402100168597565659779041117379485904376439961010398849836229149948934376935297898999846010880000000000 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) / ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2))))) + ((q11EdgeS004G017082E2LogUp - q11EdgeS004G017082E2LogDown) / q11EdgeS004G017082E2LogDown)) + ((q11EdgeS004G017082E2LogK : Rat) * L2.lo)) = N3.frac (-13223974120407403197231367946164931657128437703892087190491340827017877989055143773768124110954356354233143728572813547149279056126386431856525502714603942591824734118577) (22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-634361957963 : Int) * 22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000 ≤ (-13223974120425970244547438632564137215352830117361016881860696788898035339790511908935625397140447585435012548559779333473526754860719373681369441499409270377250095439183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17078076606771056652890739811212569063080990449476204077624840336672945413981518801449716829036718591641877950244911310229403851696563928122290764413249965012546058452992 rfl
  have hInt114 : (-13223974120425970244547438632564137215352830117361016881860696788898035339790511908935625397140447585435012548559779333473526754860719373681369441499409270377250095439183 : Int) * 1099511627776 < ((-634361957963 : Int)+1) * 22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5842455005060550280151476999205805413545967885888362720813655859624349389029212597042342716173456039215593260636428349397058498614809865720433837442750034987453941547007 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) / ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2))))) + ((q11EdgeS004G017082E2LogK : Rat) * L2.hi))) = N3.frac (-634361957963) 1099511627776 := root129_rdn_cert (-634361957963 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-634361957961 : Int)-1) * 22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000 < (-13223974120407403197231367946164931657128437703892087190491340827017877989055143773768124110954356354233143728572813547149279056126386431856525502714603942591824734118577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14572229412426342086916650477322641388262143872129509370808358282432019523591716992000449753433291077873481563956958624611409344758061144728171491187530239184998129205247 rfl
  have hInt118 : (-13223974120407403197231367946164931657128437703892087190491340827017877989055143773768124110954356354233143728572813547149279056126386431856525502714603942591824734118577 : Int) * 1099511627776 ≤ (-634361957961 : Int) * 22920531611831606933042216810418374476626958335364566798438496196297294803010731398492059545210174630857471210881339659626462350311373793842724601856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8348302199405264846125566333095733088364814463235057427630137913865275279419014406491609791776883552983989646924381035015053005553312649114553110668469760815001870794752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) / ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2))))) + ((q11EdgeS004G017082E2LogUp - q11EdgeS004G017082E2LogDown) / q11EdgeS004G017082E2LogDown)) + ((q11EdgeS004G017082E2LogK : Rat) * L2.lo))) = N3.frac (-634361957961) 1099511627776 := root129_rup_cert (-634361957961 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G017082E2LogPositive.lo = N3.frac (-634361957963) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G017082E2LogPositive.hi = N3.frac (-634361957961) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-634361957963 : Int) * 1099511627776 = (-634361957963 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) / ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2))))) + ((q11EdgeS004G017082E2LogK : Rat) * L2.hi))) = q11EdgeS004G017082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-634361957961 : Int) * 1099511627776 = (-634361957961 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082E2LogY * q11EdgeS004G017082E2LogP6) / ((1 : Rat) - (q11EdgeS004G017082E2LogY ^ 2))))) + ((q11EdgeS004G017082E2LogUp - q11EdgeS004G017082E2LogDown) / q11EdgeS004G017082E2LogDown)) + ((q11EdgeS004G017082E2LogK : Rat) * L2.lo))) = q11EdgeS004G017082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G017082E2LogValue : QI := ⟨((-634361957963 : Rat) / 1099511627776), ((-634361957961 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082E2LogValue_exact : logI q11EdgeS004G017082E2LogArgument = q11EdgeS004G017082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082E2LogArgument q11EdgeS004G017082E2LogK q11EdgeS004G017082E2LogPositive q11EdgeS004G017082E2LogValue q11EdgeS004G017082E2LogK_exact q11EdgeS004G017082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E2LogArgument = N3.frac (70725464334973572027769564416240979878721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (70725464334973572027769564416240979878721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70725464334973572027769564416240979878720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082E2LogPositive.lo = N3.frac (-634361957963) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G017082E2LogPositive.hi = N3.frac (-634361957961) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G017082E2LogValue.lo = N3.frac (-634361957963) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G017082E2LogValue.hi = N3.frac (-634361957961) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-634361957963 : Int) * 1099511627776 = (-634361957963 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G017082E2LogPositive.lo = q11EdgeS004G017082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-634361957961 : Int) * 1099511627776 = (-634361957961 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G017082E2LogPositive.hi = q11EdgeS004G017082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082E2AtanMagnitude : Rat := ((35893450414853062561 : Rat) / 263509249462500000000)
def q11EdgeS004G017082E2AtanReduced : Rat := ((35893450414853062561 : Rat) / 263509249462500000000)
def q11EdgeS004G017082E2AtanRatio : Rat := ((-119935447803087749756 : Rat) / 1089930448264853062561)
def q11EdgeS004G017082E2AtanDown : Rat := ((-120989756413 : Rat) / 1099511627776)
def q11EdgeS004G017082E2AtanUp : Rat := ((-30247439103 : Rat) / 274877906944)
def q11EdgeS004G017082E2AtanIndex : Nat := 1
theorem q11EdgeS004G017082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082E2AtanArgument = q11EdgeS004G017082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082E2AtanArgument = N3.frac (35893450414853062561) (263509249462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (0 : Int) * 263509249462500000000 ≤ (35893450414853062561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35893450414853062561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082E2AtanMagnitude = N3.frac (35893450414853062561) (263509249462500000000) := rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35893450414853062561 : Int) * 263509249462500000000 = (35893450414853062561 : Int) * 263509249462500000000 := rfl
  have hBridge11 : q11EdgeS004G017082E2AtanArgument = q11EdgeS004G017082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082E2AtanMagnitude = q11EdgeS004G017082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G017082E2AtanMagnitude = N3.frac (35893450414853062561) (263509249462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (35893450414853062561 : Int) * 1 ≤ (1 : Int) * 263509249462500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227615799047646937439 rfl
  have hBridge6 : q11EdgeS004G017082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082E2AtanReduced = N3.frac (35893450414853062561) (263509249462500000000) := rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35893450414853062561 : Int) * 263509249462500000000 = (35893450414853062561 : Int) * 263509249462500000000 := rfl
  have hBridge11 : q11EdgeS004G017082E2AtanMagnitude = q11EdgeS004G017082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082E2AtanIndex_exact : atIdx q11EdgeS004G017082E2AtanReduced = q11EdgeS004G017082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G017082E2AtanReduced = N3.frac (35893450414853062561) (263509249462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt12 : (1 : Int) * 263509249462500000000 ≤ (35893450414853062561 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23638353856324500488 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (35893450414853062561 : Int) * 8 < (3 : Int) * 263509249462500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503380145068675499511 rfl
  have hBridge25 : q11EdgeS004G017082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G017082E2AtanIndex]
theorem q11EdgeS004G017082E2AtanRatio_exact : (q11EdgeS004G017082E2AtanReduced - (q11EdgeS004G017082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082E2AtanReduced * ((q11EdgeS004G017082E2AtanIndex : Rat) / 4)) = q11EdgeS004G017082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G017082E2AtanReduced = N3.frac (35893450414853062561) (263509249462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G017082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G017082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G017082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((35893450414853062561 : Int) * 4 - (1 : Int) * 263509249462500000000) * (263509249462500000000 : Int) = (-29983861950771937439 : Int) * 263509249462500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G017082E2AtanReduced - ((q11EdgeS004G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-29983861950771937439) (263509249462500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1054036997850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35893450414853062561 : Int) * (1 : Int) * (1054036997850000000000 : Int) = (35893450414853062561 : Int) * 263509249462500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G017082E2AtanReduced * ((q11EdgeS004G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (35893450414853062561) (1054036997850000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1054036997850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1054036997850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1054036997850000000000 + (35893450414853062561 : Int) * 1) * (1054036997850000000000 : Int) = (1089930448264853062561 : Int) * 1 * 1054036997850000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082E2AtanReduced * ((q11EdgeS004G017082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1089930448264853062561) (1054036997850000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1054036997850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1089930448264853062561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1089930448264853062561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-29983861950771937439 : Int) * 1054036997850000000000 * (1089930448264853062561 : Int) = (-119935447803087749756 : Int) * 263509249462500000000 * (1089930448264853062561 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082E2AtanReduced - ((q11EdgeS004G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082E2AtanReduced * ((q11EdgeS004G017082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-119935447803087749756) (1089930448264853062561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082E2AtanRatio = N3.frac (-119935447803087749756) (1089930448264853062561) := rfl
  have hInt35 : (1089930448264853062561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1089930448264853062561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-119935447803087749756 : Int) * 1089930448264853062561 = (-119935447803087749756 : Int) * 1089930448264853062561 := rfl
  have hBridge38 : ((q11EdgeS004G017082E2AtanReduced - ((q11EdgeS004G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082E2AtanReduced * ((q11EdgeS004G017082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082E2AtanDown_exact : rdn q11EdgeS004G017082E2AtanRatio = q11EdgeS004G017082E2AtanDown := by
  have hBridge1 : q11EdgeS004G017082E2AtanRatio = N3.frac (-119935447803087749756) (1089930448264853062561) := rfl
  have hInt2 : 0 < (1089930448264853062561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-120989756413 : Int) * 1089930448264853062561 ≤ (-119935447803087749756 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659975695307933131037 rfl
  have hInt4 : (-119935447803087749756 : Int) * 1099511627776 < ((-120989756413 : Int)+1) * 1089930448264853062561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429954752956919931523 rfl
  have hBridge5 : (rdn q11EdgeS004G017082E2AtanRatio) = N3.frac (-120989756413) 1099511627776 := root129_rdn_cert (-120989756413 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120989756413 : Int) * 1099511627776 = (-120989756413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082E2AtanRatio) = q11EdgeS004G017082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082E2AtanUp_exact : rup q11EdgeS004G017082E2AtanRatio = q11EdgeS004G017082E2AtanUp := by
  have hBridge1 : q11EdgeS004G017082E2AtanRatio = N3.frac (-119935447803087749756) (1089930448264853062561) := rfl
  have hInt2 : 0 < (1089930448264853062561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-120989756412 : Int)-1) * 1089930448264853062561 < (-119935447803087749756 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659975695307933131036 rfl
  have hInt4 : (-119935447803087749756 : Int) * 1099511627776 ≤ (-120989756412 : Int) * 1089930448264853062561 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429954752956919931524 rfl
  have hBridge5 : (rup q11EdgeS004G017082E2AtanRatio) = N3.frac (-120989756412) 1099511627776 := root129_rup_cert (-120989756412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082E2AtanUp = N3.frac (-30247439103) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120989756412 : Int) * 274877906944 = (-30247439103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082E2AtanRatio) = q11EdgeS004G017082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082E2AtanH0 : Rat := ((8911641773332291260933416042528725806712629298276705638556277334050191423091148128163291576497228423408047650812092654118413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G017082E2AtanH1 : Rat := ((2449294833447231032094891023926914686847061529337391855260900192238736486683944996190491998069401883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G017082E2AtanH2 : Rat := ((1213933624235792489584108794733516896780486913990446040755696614105282742013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G017082E2AtanH3 : Rat := ((143339501896324664732066957815562089018324421354479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G017082E2AtanH4 : Rat := ((13166437325349027250128815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G017082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082E2AtanP1 : Rat := ((14638521156877074626569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G017082E2AtanP2 : Rat := ((214286301660337727289611472288099150800711761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G017082E2AtanP3 : Rat := ((3136834560483796825041528872950605288592036307927896001118481378009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G017082E2AtanP4 : Rat := ((45918619079265259419321110329570838424219992525397012855503838193935640119345624203721121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G017082E2AtanP5 : Rat := ((672180676886403796627071084732928823299408855010141026333813462739836820029735585740292321623658786181293063849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G017082E2AtanP6 : Rat := ((9839731059845574801851141775738879383108933551152671616517552797854474851963296095472897870051262781045107540235078720952911548804081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G017082E2AtanH6_exact : hsum (-q11EdgeS004G017082E2AtanDown ^ 2) 6 0 = q11EdgeS004G017082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge8 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (-14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082E2AtanH5_exact : hsum (-q11EdgeS004G017082E2AtanDown ^ 2) 5 1 = q11EdgeS004G017082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge8 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (-14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14638521156877074626569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH6)) = q11EdgeS004G017082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E2AtanDown ^ 2) 5 0 q11EdgeS004G017082E2AtanH6 q11EdgeS004G017082E2AtanH5 q11EdgeS004G017082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9e3c1193a6f34e95 : q11EdgeS004G017082E2AtanH4 = N3.frac (13166437325349027250128815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanH4_exact : hsum (-q11EdgeS004G017082E2AtanDown ^ 2) 4 2 = q11EdgeS004G017082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge8 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (-14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E2AtanH4 = N3.frac (13166437325349027250128815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e3c1193a6f34e95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14638521156877074626569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14638521156877074626569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH5) = N3.frac (-14638521156877074626569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14638521156877074626569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13166437325349027250128815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH5)) = N3.frac (13166437325349027250128815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13166437325349027250128815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13166437325349027250128815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH5)) = q11EdgeS004G017082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E2AtanDown ^ 2) 4 1 q11EdgeS004G017082E2AtanH5 q11EdgeS004G017082E2AtanH4 q11EdgeS004G017082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_64a118c60c368ef5 : q11EdgeS004G017082E2AtanH3 = N3.frac (143339501896324664732066957815562089018324421354479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanH3_exact : hsum (-q11EdgeS004G017082E2AtanDown ^ 2) 3 3 = q11EdgeS004G017082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge8 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (-14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E2AtanH3 = N3.frac (143339501896324664732066957815562089018324421354479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_64a118c60c368ef5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E2AtanH4 = N3.frac (13166437325349027250128815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e3c1193a6f34e95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14638521156877074626569 : Int) * (13166437325349027250128815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-192737171347817738585405803335704275373271485735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH4) = N3.frac (-192737171347817738585405803335704275373271485735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-192737171347817738585405803335704275373271485735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143339501896324664732066957815562089018324421354479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH4)) = N3.frac (143339501896324664732066957815562089018324421354479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143339501896324664732066957815562089018324421354479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143339501896324664732066957815562089018324421354479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH4)) = q11EdgeS004G017082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E2AtanDown ^ 2) 3 2 q11EdgeS004G017082E2AtanH4 q11EdgeS004G017082E2AtanH3 q11EdgeS004G017082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a38d58655074b8ef : q11EdgeS004G017082E2AtanH2 = N3.frac (1213933624235792489584108794733516896780486913990446040755696614105282742013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanH2_exact : hsum (-q11EdgeS004G017082E2AtanDown ^ 2) 2 4 = q11EdgeS004G017082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge8 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (-14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E2AtanH2 = N3.frac (1213933624235792489584108794733516896780486913990446040755696614105282742013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a38d58655074b8ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E2AtanH3 = N3.frac (143339501896324664732066957815562089018324421354479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_64a118c60c368ef5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14638521156877074626569 : Int) * (143339501896324664732066957815562089018324421354479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2098278331125570163423274656265126937591885308871579444515296678100552551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH3) = N3.frac (-2098278331125570163423274656265126937591885308871579444515296678100552551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2098278331125570163423274656265126937591885308871579444515296678100552551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213933624235792489584108794733516896780486913990446040755696614105282742013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH3)) = N3.frac (1213933624235792489584108794733516896780486913990446040755696614105282742013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213933624235792489584108794733516896780486913990446040755696614105282742013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213933624235792489584108794733516896780486913990446040755696614105282742013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH3)) = q11EdgeS004G017082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E2AtanDown ^ 2) 2 3 q11EdgeS004G017082E2AtanH3 q11EdgeS004G017082E2AtanH2 q11EdgeS004G017082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aacf24299bb6006f : q11EdgeS004G017082E2AtanH1 = N3.frac (2449294833447231032094891023926914686847061529337391855260900192238736486683944996190491998069401883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanH1_exact : hsum (-q11EdgeS004G017082E2AtanDown ^ 2) 1 5 = q11EdgeS004G017082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge8 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (-14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E2AtanH1 = N3.frac (2449294833447231032094891023926914686847061529337391855260900192238736486683944996190491998069401883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aacf24299bb6006f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E2AtanH2 = N3.frac (1213933624235792489584108794733516896780486913990446040755696614105282742013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a38d58655074b8ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14638521156877074626569 : Int) * (1213933624235792489584108794733516896780486913990446040755696614105282742013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17770193041420113071359046698918005519062193984542094027932864795927296592694839086029212342343397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH2) = N3.frac (-17770193041420113071359046698918005519062193984542094027932864795927296592694839086029212342343397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17770193041420113071359046698918005519062193984542094027932864795927296592694839086029212342343397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449294833447231032094891023926914686847061529337391855260900192238736486683944996190491998069401883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH2)) = N3.frac (2449294833447231032094891023926914686847061529337391855260900192238736486683944996190491998069401883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449294833447231032094891023926914686847061529337391855260900192238736486683944996190491998069401883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449294833447231032094891023926914686847061529337391855260900192238736486683944996190491998069401883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH2)) = q11EdgeS004G017082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E2AtanDown ^ 2) 1 4 q11EdgeS004G017082E2AtanH2 q11EdgeS004G017082E2AtanH1 q11EdgeS004G017082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_570ab2a0fff351e8 : q11EdgeS004G017082E2AtanH0 = N3.frac (8911641773332291260933416042528725806712629298276705638556277334050191423091148128163291576497228423408047650812092654118413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanH0_exact : hsum (-q11EdgeS004G017082E2AtanDown ^ 2) 0 6 = q11EdgeS004G017082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge8 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (-14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082E2AtanH0 = N3.frac (8911641773332291260933416042528725806712629298276705638556277334050191423091148128163291576497228423408047650812092654118413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_570ab2a0fff351e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082E2AtanH1 = N3.frac (2449294833447231032094891023926914686847061529337391855260900192238736486683944996190491998069401883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aacf24299bb6006f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14638521156877074626569 : Int) * (2449294833447231032094891023926914686847061529337391855260900192238736486683944996190491998069401883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35854054238847002224343888461710337839801273876553833401957336363152587197206611228429572618449162517356840073477410429427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH1) = N3.frac (-35854054238847002224343888461710337839801273876553833401957336363152587197206611228429572618449162517356840073477410429427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35854054238847002224343888461710337839801273876553833401957336363152587197206611228429572618449162517356840073477410429427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911641773332291260933416042528725806712629298276705638556277334050191423091148128163291576497228423408047650812092654118413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH1)) = N3.frac (8911641773332291260933416042528725806712629298276705638556277334050191423091148128163291576497228423408047650812092654118413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911641773332291260933416042528725806712629298276705638556277334050191423091148128163291576497228423408047650812092654118413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911641773332291260933416042528725806712629298276705638556277334050191423091148128163291576497228423408047650812092654118413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082E2AtanDown ^ 2)) * q11EdgeS004G017082E2AtanH1)) = q11EdgeS004G017082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082E2AtanDown ^ 2) 0 5 q11EdgeS004G017082E2AtanH1 q11EdgeS004G017082E2AtanH0 q11EdgeS004G017082E2AtanH1_exact hBridge33
theorem q11EdgeS004G017082E2AtanP0_exact : (q11EdgeS004G017082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G017082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ee25b88ccb8093c4 : q11EdgeS004G017082E2AtanP1 = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanP1_exact : (q11EdgeS004G017082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G017082E2AtanP1 = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee25b88ccb8093c4
  have hBridge2 : q11EdgeS004G017082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge10 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14638521156877074626569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E2AtanP0 * (q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14638521156877074626569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14638521156877074626569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E2AtanP0 * (q11EdgeS004G017082E2AtanDown ^ 2)) = q11EdgeS004G017082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2AtanDown ^ 2) 0 q11EdgeS004G017082E2AtanP0 q11EdgeS004G017082E2AtanP1 q11EdgeS004G017082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5eb4b611e1aed8d6 : q11EdgeS004G017082E2AtanP2 = N3.frac (214286301660337727289611472288099150800711761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanP2_exact : (q11EdgeS004G017082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G017082E2AtanP2 = N3.frac (214286301660337727289611472288099150800711761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eb4b611e1aed8d6
  have hBridge2 : q11EdgeS004G017082E2AtanP1 = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee25b88ccb8093c4
  have hBridge3 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge10 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14638521156877074626569 : Int) * (14638521156877074626569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (214286301660337727289611472288099150800711761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E2AtanP1 * (q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (214286301660337727289611472288099150800711761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214286301660337727289611472288099150800711761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (214286301660337727289611472288099150800711761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E2AtanP1 * (q11EdgeS004G017082E2AtanDown ^ 2)) = q11EdgeS004G017082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2AtanDown ^ 2) 1 q11EdgeS004G017082E2AtanP1 q11EdgeS004G017082E2AtanP2 q11EdgeS004G017082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_242909160a18cc83 : q11EdgeS004G017082E2AtanP3 = N3.frac (3136834560483796825041528872950605288592036307927896001118481378009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanP3_exact : (q11EdgeS004G017082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G017082E2AtanP3 = N3.frac (3136834560483796825041528872950605288592036307927896001118481378009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_242909160a18cc83
  have hBridge2 : q11EdgeS004G017082E2AtanP2 = N3.frac (214286301660337727289611472288099150800711761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eb4b611e1aed8d6
  have hBridge3 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge10 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214286301660337727289611472288099150800711761 : Int) * (14638521156877074626569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3136834560483796825041528872950605288592036307927896001118481378009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E2AtanP2 * (q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (3136834560483796825041528872950605288592036307927896001118481378009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3136834560483796825041528872950605288592036307927896001118481378009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3136834560483796825041528872950605288592036307927896001118481378009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E2AtanP2 * (q11EdgeS004G017082E2AtanDown ^ 2)) = q11EdgeS004G017082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2AtanDown ^ 2) 2 q11EdgeS004G017082E2AtanP2 q11EdgeS004G017082E2AtanP3 q11EdgeS004G017082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_10e79ea359ab7235 : q11EdgeS004G017082E2AtanP4 = N3.frac (45918619079265259419321110329570838424219992525397012855503838193935640119345624203721121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanP4_exact : (q11EdgeS004G017082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G017082E2AtanP4 = N3.frac (45918619079265259419321110329570838424219992525397012855503838193935640119345624203721121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10e79ea359ab7235
  have hBridge2 : q11EdgeS004G017082E2AtanP3 = N3.frac (3136834560483796825041528872950605288592036307927896001118481378009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_242909160a18cc83
  have hBridge3 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge10 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3136834560483796825041528872950605288592036307927896001118481378009 : Int) * (14638521156877074626569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (45918619079265259419321110329570838424219992525397012855503838193935640119345624203721121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E2AtanP3 * (q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (45918619079265259419321110329570838424219992525397012855503838193935640119345624203721121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45918619079265259419321110329570838424219992525397012855503838193935640119345624203721121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (45918619079265259419321110329570838424219992525397012855503838193935640119345624203721121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E2AtanP3 * (q11EdgeS004G017082E2AtanDown ^ 2)) = q11EdgeS004G017082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2AtanDown ^ 2) 3 q11EdgeS004G017082E2AtanP3 q11EdgeS004G017082E2AtanP4 q11EdgeS004G017082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_16eead21a67dbbda : q11EdgeS004G017082E2AtanP5 = N3.frac (672180676886403796627071084732928823299408855010141026333813462739836820029735585740292321623658786181293063849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanP5_exact : (q11EdgeS004G017082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G017082E2AtanP5 = N3.frac (672180676886403796627071084732928823299408855010141026333813462739836820029735585740292321623658786181293063849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16eead21a67dbbda
  have hBridge2 : q11EdgeS004G017082E2AtanP4 = N3.frac (45918619079265259419321110329570838424219992525397012855503838193935640119345624203721121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10e79ea359ab7235
  have hBridge3 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge10 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45918619079265259419321110329570838424219992525397012855503838193935640119345624203721121 : Int) * (14638521156877074626569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (672180676886403796627071084732928823299408855010141026333813462739836820029735585740292321623658786181293063849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E2AtanP4 * (q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (672180676886403796627071084732928823299408855010141026333813462739836820029735585740292321623658786181293063849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (672180676886403796627071084732928823299408855010141026333813462739836820029735585740292321623658786181293063849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (672180676886403796627071084732928823299408855010141026333813462739836820029735585740292321623658786181293063849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E2AtanP4 * (q11EdgeS004G017082E2AtanDown ^ 2)) = q11EdgeS004G017082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2AtanDown ^ 2) 4 q11EdgeS004G017082E2AtanP4 q11EdgeS004G017082E2AtanP5 q11EdgeS004G017082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e2bbf7ac525028df : q11EdgeS004G017082E2AtanP6 = N3.frac (9839731059845574801851141775738879383108933551152671616517552797854474851963296095472897870051262781045107540235078720952911548804081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanP6_exact : (q11EdgeS004G017082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G017082E2AtanP6 = N3.frac (9839731059845574801851141775738879383108933551152671616517552797854474851963296095472897870051262781045107540235078720952911548804081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e2bbf7ac525028df
  have hBridge2 : q11EdgeS004G017082E2AtanP5 = N3.frac (672180676886403796627071084732928823299408855010141026333813462739836820029735585740292321623658786181293063849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16eead21a67dbbda
  have hBridge3 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120989756413 : Int) * (-120989756413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14638521156877074626569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082E2AtanDown ^ 2) = (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanDown) := pow_two q11EdgeS004G017082E2AtanDown
  have hBridge10 : (q11EdgeS004G017082E2AtanDown ^ 2) = N3.frac (14638521156877074626569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (672180676886403796627071084732928823299408855010141026333813462739836820029735585740292321623658786181293063849 : Int) * (14638521156877074626569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9839731059845574801851141775738879383108933551152671616517552797854474851963296095472897870051262781045107540235078720952911548804081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082E2AtanP5 * (q11EdgeS004G017082E2AtanDown ^ 2)) = N3.frac (9839731059845574801851141775738879383108933551152671616517552797854474851963296095472897870051262781045107540235078720952911548804081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9839731059845574801851141775738879383108933551152671616517552797854474851963296095472897870051262781045107540235078720952911548804081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9839731059845574801851141775738879383108933551152671616517552797854474851963296095472897870051262781045107540235078720952911548804081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082E2AtanP5 * (q11EdgeS004G017082E2AtanDown ^ 2)) = q11EdgeS004G017082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082E2AtanDown ^ 2) 5 q11EdgeS004G017082E2AtanP5 q11EdgeS004G017082E2AtanP6 q11EdgeS004G017082E2AtanP5_exact hBridge19
def q11EdgeS004G017082E2AtanSeries : QI := ⟨((-16945302589819708616075226025469926773926022187529270452000580245181957483336148008839528226705668085290329982707130565311565447474244575204023842154996327434517 : Rat) / (45045 * 2 ^ 520)), ((-16945302589670839241444028140712086179842406264529509201255639337528708259103588771642759645481552427733823736201143376631232753971461732632547024914337758787307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G017082E2AtanShifted : QI := ⟨((1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G017082E2AtanPositive : QI := ⟨((1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G017082E2AtanValue : QI := ⟨((148851957657 : Rat) / 1099511627776), ((148851957659 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c8e51b39a863de2d : q11EdgeS004G017082E2AtanSeries.lo = N3.frac (-16945302589819708616075226025469926773926022187529270452000580245181957483336148008839528226705668085290329982707130565311565447474244575204023842154996327434517) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc07aefb30b7246f : q11EdgeS004G017082E2AtanSeries.hi = N3.frac (-16945302589670839241444028140712086179842406264529509201255639337528708259103588771642759645481552427733823736201143376631232753971461732632547024914337758787307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanSeries_exact : atser q11EdgeS004G017082E2AtanRatio = q11EdgeS004G017082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082E2AtanRatio q11EdgeS004G017082E2AtanDown q11EdgeS004G017082E2AtanUp q11EdgeS004G017082E2AtanH0 q11EdgeS004G017082E2AtanP6 q11EdgeS004G017082E2AtanSeries
    q11EdgeS004G017082E2AtanDown_exact q11EdgeS004G017082E2AtanUp_exact q11EdgeS004G017082E2AtanH0_exact q11EdgeS004G017082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E2AtanDown = N3.frac (-120989756413) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082E2AtanUp = N3.frac (-30247439103) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G017082E2AtanH0 = N3.frac (8911641773332291260933416042528725806712629298276705638556277334050191423091148128163291576497228423408047650812092654118413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_570ab2a0fff351e8
  have hBridge7 : q11EdgeS004G017082E2AtanP6 = N3.frac (9839731059845574801851141775738879383108933551152671616517552797854474851963296095472897870051262781045107540235078720952911548804081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e2bbf7ac525028df
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-120989756413 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120989756412 rfl
  have hBridge11 : q11EdgeS004G017082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-120989756413 : Int) * (8911641773332291260933416042528725806712629298276705638556277334050191423091148128163291576497228423408047650812092654118413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1078217367395389278967502629997536983909427939089265735881027615638805690995819835522977552928694422717759712575651971856573450128132569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanH0) = N3.frac (-1078217367395389278967502629997536983909427939089265735881027615638805690995819835522977552928694422717759712575651971856573450128132569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G017082E2AtanDown) = N3.frac (120989756413) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-120989756413) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (120989756413 : Int) * (9839731059845574801851141775738879383108933551152671616517552797854474851963296095472897870051262781045107540235078720952911548804081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1190506664100146420671940384932575289655937576998164814256637660351279541361073429407859905340728811701700514858431771205972367532940321650321453 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G017082E2AtanDown) * q11EdgeS004G017082E2AtanP6) = N3.frac (1190506664100146420671940384932575289655937576998164814256637660351279541361073429407859905340728811701700514858431771205972367532940321650321453) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1190506664100146420671940384932575289655937576998164814256637660351279541361073429407859905340728811701700514858431771205972367532940321650321453 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1190506664100146420671940384932575289655937576998164814256637660351279541361073429407859905340728811701700514858431771205972367532940321650321453 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G017082E2AtanDown) * q11EdgeS004G017082E2AtanP6) / (13 : Rat)) = N3.frac (1190506664100146420671940384932575289655937576998164814256637660351279541361073429407859905340728811701700514858431771205972367532940321650321453) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1078217367395389278967502629997536983909427939089265735881027615638805690995819835522977552928694422717759712575651971856573450128132569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1190506664100146420671940384932575289655937576998164814256637660351279541361073429407859905340728811701700514858431771205972367532940321650321453 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16945302589819708616075226025469926773926022187529270452000580245181957483336148008839528226705668085290329982707130565311565447474244575204023842154996327434517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanH0) - (((-q11EdgeS004G017082E2AtanDown) * q11EdgeS004G017082E2AtanP6) / (13 : Rat))) = N3.frac (-16945302589819708616075226025469926773926022187529270452000580245181957483336148008839528226705668085290329982707130565311565447474244575204023842154996327434517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1078217367395389278967502629997536983909427939089265735881027615638805690995819835522977552928694422717759712575651971856573450128132569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1190506664100146420671940384932575289655937576998164814256637660351279541361073429407859905340728811701700514858431771205972367532940321650321453 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16945302589811458404893012010774670227058439440771954804591982963019158984349913641617895987839871616146318732042037780743596515299787186697020565725959599765227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanH0) + (((-q11EdgeS004G017082E2AtanDown) * q11EdgeS004G017082E2AtanP6) / (13 : Rat))) = N3.frac (-16945302589811458404893012010774670227058439440771954804591982963019158984349913641617895987839871616146318732042037780743596515299787186697020565725959599765227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30247439103 : Int) * 1099511627776 - (-120989756413 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G017082E2AtanUp - q11EdgeS004G017082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-16945302589811458404893012010774670227058439440771954804591982963019158984349913641617895987839871616146318732042037780743596515299787186697020565725959599765227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16945302589670839241444028140712086179842406264529509201255639337528708259103588771642759645481552427733823736201143376631232753971461732632547024914337758787307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanH0) + (((-q11EdgeS004G017082E2AtanDown) * q11EdgeS004G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G017082E2AtanUp - q11EdgeS004G017082E2AtanDown)) = N3.frac (-16945302589670839241444028140712086179842406264529509201255639337528708259103588771642759645481552427733823736201143376631232753971461732632547024914337758787307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G017082E2AtanSeries.lo = N3.frac (-16945302589819708616075226025469926773926022187529270452000580245181957483336148008839528226705668085290329982707130565311565447474244575204023842154996327434517) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8e51b39a863de2d
  have hBridge53 : q11EdgeS004G017082E2AtanSeries.hi = N3.frac (-16945302589670839241444028140712086179842406264529509201255639337528708259103588771642759645481552427733823736201143376631232753971461732632547024914337758787307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc07aefb30b7246f
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-16945302589819708616075226025469926773926022187529270452000580245181957483336148008839528226705668085290329982707130565311565447474244575204023842154996327434517 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16945302589819708616075226025469926773926022187529270452000580245181957483336148008839528226705668085290329982707130565311565447474244575204023842154996327434517 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanH0) - (((-q11EdgeS004G017082E2AtanDown) * q11EdgeS004G017082E2AtanP6) / (13 : Rat))) = q11EdgeS004G017082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-16945302589670839241444028140712086179842406264529509201255639337528708259103588771642759645481552427733823736201143376631232753971461732632547024914337758787307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16945302589670839241444028140712086179842406264529509201255639337528708259103588771642759645481552427733823736201143376631232753971461732632547024914337758787307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G017082E2AtanDown * q11EdgeS004G017082E2AtanH0) + (((-q11EdgeS004G017082E2AtanDown) * q11EdgeS004G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G017082E2AtanUp - q11EdgeS004G017082E2AtanDown)) = q11EdgeS004G017082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9972433776637177 : q11EdgeS004G017082E2AtanShifted.lo = N3.frac (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed42acab47288ec9 : q11EdgeS004G017082E2AtanShifted.hi = N3.frac (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanShifted_exact : atanS q11EdgeS004G017082E2AtanReduced = q11EdgeS004G017082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082E2AtanReduced q11EdgeS004G017082E2AtanRatio q11EdgeS004G017082E2AtanIndex q11EdgeS004G017082E2AtanSeries q11EdgeS004G017082E2AtanShifted
    q11EdgeS004G017082E2AtanIndex_exact q11EdgeS004G017082E2AtanRatio_exact q11EdgeS004G017082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082E2AtanSeries.lo = N3.frac (-16945302589819708616075226025469926773926022187529270452000580245181957483336148008839528226705668085290329982707130565311565447474244575204023842154996327434517) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8e51b39a863de2d
  have hBridge9 : q11EdgeS004G017082E2AtanSeries.hi = N3.frac (-16945302589670839241444028140712086179842406264529509201255639337528708259103588771642759645481552427733823736201143376631232753971461732632547024914337758787307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc07aefb30b7246f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16945302589819708616075226025469926773926022187529270452000580245181957483336148008839528226705668085290329982707130565311565447474244575204023842154996327434517 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G017082E2AtanSeries.lo) = N3.frac (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16945302589670839241444028140712086179842406264529509201255639337528708259103588771642759645481552427733823736201143376631232753971461732632547024914337758787307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G017082E2AtanSeries.hi) = N3.frac (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082E2AtanShifted.lo = N3.frac (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9972433776637177
  have hBridge21 : q11EdgeS004G017082E2AtanShifted.hi = N3.frac (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed42acab47288ec9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G017082E2AtanSeries.lo) = q11EdgeS004G017082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G017082E2AtanSeries.hi) = q11EdgeS004G017082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5d3eb61582f2ce04 : q11EdgeS004G017082E2AtanPositive.lo = N3.frac (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5836eeecce3b0d84 : q11EdgeS004G017082E2AtanPositive.hi = N3.frac (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082E2AtanPositive_exact : atanP q11EdgeS004G017082E2AtanMagnitude = q11EdgeS004G017082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082E2AtanMagnitude q11EdgeS004G017082E2AtanReduced q11EdgeS004G017082E2AtanShifted q11EdgeS004G017082E2AtanPositive
    q11EdgeS004G017082E2AtanReduced_exact q11EdgeS004G017082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E2AtanMagnitude = N3.frac (35893450414853062561) (263509249462500000000) := rfl
  have hInt5 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (35893450414853062561 : Int) * 1 ≤ (1 : Int) * 263509249462500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227615799047646937439 rfl
  have hBridge8 : q11EdgeS004G017082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082E2AtanShifted.lo = N3.frac (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9972433776637177
  have hBridge10 : q11EdgeS004G017082E2AtanShifted.hi = N3.frac (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed42acab47288ec9
  have hBridge11 : q11EdgeS004G017082E2AtanPositive.lo = N3.frac (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d3eb61582f2ce04
  have hBridge12 : q11EdgeS004G017082E2AtanPositive.hi = N3.frac (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5836eeecce3b0d84
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G017082E2AtanShifted.lo = q11EdgeS004G017082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G017082E2AtanShifted.hi = q11EdgeS004G017082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G017082E2AtanValue_exact : atanI q11EdgeS004G017082E2AtanArgument = q11EdgeS004G017082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082E2AtanArgument q11EdgeS004G017082E2AtanMagnitude q11EdgeS004G017082E2AtanPositive q11EdgeS004G017082E2AtanValue
    q11EdgeS004G017082E2AtanMagnitude_exact q11EdgeS004G017082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E2AtanArgument = N3.frac (35893450414853062561) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (0 : Int) * 263509249462500000000 ≤ (35893450414853062561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35893450414853062561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082E2AtanPositive.lo = N3.frac (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d3eb61582f2ce04
  have hBridge10 : q11EdgeS004G017082E2AtanPositive.hi = N3.frac (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5836eeecce3b0d84
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (148851957657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 389862382644368425188070733049280674553327227898734079192714332671345862254788325610749087364492696677880189686216842330802198697661085648562221662626560516075137647062810624 rfl
  have hInt13 : (1996177460048163139690814908545072949748235870811101780218383323428786188539093332260009131677077904928912943483462166941423223725155770982371087163973012926594041986860315899 : Int) * 1099511627776 < ((148851957657 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14355125610623802628286342256310639706606536868502251265034771634917688823650068206860941043517542579208288878966377497530216933413279667360156130863717631483924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS004G017082E2AtanPositive.lo) = N3.frac (148851957657) 1099511627776 := root129_rdn_cert (148851957657 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((148851957659 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1254959759129064192529128592063638433527636910856145524332147778054080209561848787120436309242956847305875542451385931825097055141594459249082313636591835127606546583789764607 rfl
  have hInt17 : (1996177460062360429628828242376709751343444577141819115749316953489764545510713209475945923470926235848595154932091775964449213815469882484232561886845346917429937249041910533 : Int) * 1099511627776 ≤ (148851957659 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13490028234139106860945284397296281947632227185544839819895338189534954476343007745351253821639078428580293526201208408035922076969346293759636038889752356872393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS004G017082E2AtanPositive.hi) = N3.frac (148851957659) 1099511627776 := root129_rup_cert (148851957659 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082E2AtanValue.lo = N3.frac (148851957657) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G017082E2AtanValue.hi = N3.frac (148851957659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (148851957657 : Int) * 1099511627776 = (148851957657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082E2AtanPositive.lo) = q11EdgeS004G017082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (148851957659 : Int) * 1099511627776 = (148851957659 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082E2AtanPositive.hi) = q11EdgeS004G017082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082E2 : EV := ⟨⟨((-32761515337 : Rat) / 1099511627776), ((-32761515335 : Rat) / 1099511627776)⟩, ⟨((-634361957963 : Rat) / 2199023255552), ((-634361957961 : Rat) / 2199023255552)⟩, ⟨((148851957657 : Rat) / 1099511627776), ((148851957659 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G017082E2AtU_exact : edge q11EdgeS004G017082E2U q11EdgeS004G017082Y = q11EdgeS004G017082E2 := by
  refine q11Edge082_exact q11EdgeS004G017082E2U q11EdgeS004G017082Y q11EdgeS004G017082E2LogArgument q11EdgeS004G017082E2AtanArgument q11EdgeS004G017082E2LogValue q11EdgeS004G017082E2AtanValue q11EdgeS004G017082E2
    q11EdgeS004G017082E2LogArgument_exact q11EdgeS004G017082E2AtanArgument_exact q11EdgeS004G017082E2LogValue_exact q11EdgeS004G017082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082E2U = N3.frac (35893450414853062561) (354871197835153445000) := rfl
  have hBridge5 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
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
  have hInt17 : 0 < (354871197835153445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354871197835153444999 rfl
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (35893450414853062561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35893450414853062561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082E2LogValue.lo = N3.frac (-634361957963) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G017082E2LogValue.hi = N3.frac (-634361957961) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-634361957963 : Int) * (2199023255552 : Int) = (-634361957963 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.lo) = N3.frac (-634361957963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-634361957961 : Int) * (2199023255552 : Int) = (-634361957961 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.hi) = N3.frac (-634361957961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082E2AtanValue.lo = N3.frac (148851957657) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G017082E2AtanValue.hi = N3.frac (148851957659) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-634361957963 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2833385213515 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2833385213515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35893450414853062561 : Int) * (-2833385213515 : Int) * (156074003353019396650673635328000 : Int) = (-20339994333495701998350127542383 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.lo) - (1 : Rat))) = N3.frac (-20339994333495701998350127542383) (156074003353019396650673635328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (148851957657 : Int) * (2438656302390928072666775552 : Int) = (245149172770124375058515625 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082E2AtanValue.lo) = N3.frac (245149172770124375058515625) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20339994333495701998350127542383 : Int) * 2438656302390928072666775552 + (245149172770124375058515625 : Int) * 156074003353019396650673635328000) * (156074003353019396650673635328000 : Int) = (-4650447276207741994605127542383 : Int) * 156074003353019396650673635328000 * 2438656302390928072666775552 := rfl
  have hBridge57 : ((q11EdgeS004G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E2AtanValue.lo)) = N3.frac (-4650447276207741994605127542383) (156074003353019396650673635328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-634361957961 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2833385213513 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2833385213513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (35893450414853062561 : Int) * (-2833385213513 : Int) * (780370016765096983253368176640000 : Int) = (-101699971667406723090920931586793 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.hi) - (1 : Rat))) = N3.frac (-101699971667406723090920931586793) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (148851957659 : Int) * (2438656302390928072666775552 : Int) = (245149172773418240676796875 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082E2AtanValue.hi) = N3.frac (245149172773418240676796875) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (780370016765096983253368176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-101699971667406723090920931586793 : Int) * 2438656302390928072666775552 + (245149172773418240676796875 : Int) * 780370016765096983253368176640000) * (780370016765096983253368176640000 : Int) = (-23252236379912886074345931586793 : Int) * 780370016765096983253368176640000 * 2438656302390928072666775552 := rfl
  have hBridge77 : ((q11EdgeS004G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E2AtanValue.hi)) = N3.frac (-23252236379912886074345931586793) (780370016765096983253368176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (156074003353019396650673635328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-32761515337 : Int) * 156074003353019396650673635328000 ≤ (-4650447276207741994605127542383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7294511807813940698194265505792 rfl
  have hInt80 : (-4650447276207741994605127542383 : Int) * 1099511627776 < ((-32761515337 : Int)+1) * 156074003353019396650673635328000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148779491545205455952479369822207 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E2AtanValue.lo))) = N3.frac (-32761515337) 1099511627776 := root129_rdn_cert (-32761515337 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (780370016765096983253368176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-32761515335 : Int)-1) * 780370016765096983253368176640000 < (-23252236379912886074345931586793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493959009700418899127810897477631 rfl
  have hInt84 : (-23252236379912886074345931586793 : Int) * 1099511627776 ≤ (-32761515335 : Int) * 780370016765096983253368176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 286411007064678084125557279162368 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E2AtanValue.hi))) = N3.frac (-32761515335) 1099511627776 := root129_rup_cert (-32761515335 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082E2.g.lo = N3.frac (-32761515337) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-32761515337 : Int) * 1099511627776 = (-32761515337 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E2AtanValue.lo))) = q11EdgeS004G017082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082E2.g.hi = N3.frac (-32761515335) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-32761515335 : Int) * 1099511627776 = (-32761515335 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082E2AtanValue.hi))) = q11EdgeS004G017082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082E2.l.lo = N3.frac (-634361957963) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-634361957963 : Int) * 2199023255552 = (-634361957963 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.lo) = q11EdgeS004G017082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082E2.l.hi = N3.frac (-634361957961) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-634361957961 : Int) * 2199023255552 = (-634361957961 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082E2LogValue.hi) = q11EdgeS004G017082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082E2.a.lo = N3.frac (148851957657) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (148851957657 : Int) * 1099511627776 = (148851957657 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G017082E2AtanValue.lo = q11EdgeS004G017082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082E2.a.hi = N3.frac (148851957659) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (148851957659 : Int) * 1099511627776 = (148851957659 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G017082E2AtanValue.hi = q11EdgeS004G017082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082E2_exact : edge (q11EdgeS004G017082X - 2) q11EdgeS004G017082Y = q11EdgeS004G017082E2 := by
  rw [q11EdgeS004G017082E2U_exact]
  exact q11EdgeS004G017082E2AtU_exact

end Li2Lean.P0.Q11Data
end
