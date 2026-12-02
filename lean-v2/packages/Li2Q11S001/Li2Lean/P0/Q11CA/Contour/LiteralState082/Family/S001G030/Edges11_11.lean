/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G030.Coordinates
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
def q11EdgeS001G030082F02U : Rat := ((982656784924090282061 : Rat) / 200585915790318445000)
def q11EdgeS001G030082F02LogArgument : Rat := ((966228877156551617730273153047578538407721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082F02AtanArgument : Rat := ((982656784924090282061 : Rat) / 24789517930000000000)
theorem q11EdgeS001G030082F02U_exact : q11EdgeS001G030082X + frequencyEdge 2 = q11EdgeS001G030082F02U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 2 + (5 : Int) * 200585915790318445000) * (200585915790318445000 : Int) = (982656784924090282061 : Int) * 200585915790318445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G030082X + frequencyEdge 2) = N3.frac (982656784924090282061) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082F02U = N3.frac (982656784924090282061) (200585915790318445000) := rfl
  have hInt9 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (982656784924090282061 : Int) * 200585915790318445000 = (982656784924090282061 : Int) * 200585915790318445000 := rfl
  have hBridge12 : (q11EdgeS001G030082X + frequencyEdge 2) = q11EdgeS001G030082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082F02LogArgument_exact : q11EdgeS001G030082F02U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082F02LogArgument := by
  have hBridge1 : q11EdgeS001G030082F02U = N3.frac (982656784924090282061) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982656784924090282061 : Int) * (982656784924090282061 : Int) * (40234709613440722488007594507218025000000 : Int) = (965614356957349826245373153047578538407721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082F02U * q11EdgeS001G030082F02U) = N3.frac (965614356957349826245373153047578538407721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02U ^ 2) = (q11EdgeS001G030082F02U * q11EdgeS001G030082F02U) := pow_two q11EdgeS001G030082F02U
  have hBridge8 : (q11EdgeS001G030082F02U ^ 2) = N3.frac (965614356957349826245373153047578538407721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((965614356957349826245373153047578538407721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (966228877156551617730273153047578538407721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082F02U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (966228877156551617730273153047578538407721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082F02LogArgument = N3.frac (966228877156551617730273153047578538407721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (966228877156551617730273153047578538407721 : Int) * 40234709613440722488007594507218025000000 = (966228877156551617730273153047578538407721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082F02U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082F02AtanArgument_exact : q11EdgeS001G030082F02U / q11EdgeS001G030082Y = q11EdgeS001G030082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G030082F02U = N3.frac (982656784924090282061) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (982656784924090282061 : Int) * 40117183158063689 * (24789517930000000000 : Int) = (982656784924090282061 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082F02U / q11EdgeS001G030082Y) = N3.frac (982656784924090282061) (24789517930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082F02AtanArgument = N3.frac (982656784924090282061) (24789517930000000000) := rfl
  have hInt10 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (982656784924090282061 : Int) * 24789517930000000000 = (982656784924090282061 : Int) * 24789517930000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082F02U / q11EdgeS001G030082Y) = q11EdgeS001G030082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082F02LogK : Int := 5
def q11EdgeS001G030082F02LogDown : Rat := ((412571281633 : Rat) / 549755813888)
def q11EdgeS001G030082F02LogUp : Rat := ((825142563267 : Rat) / 1099511627776)
def q11EdgeS001G030082F02LogY : Rat := ((-137184532255 : Rat) / 962327095521)
theorem q11EdgeS001G030082F02LogK_exact : logRed q11EdgeS001G030082F02LogArgument = q11EdgeS001G030082F02LogK := by
  have hBridge1 : q11EdgeS001G030082F02LogArgument = N3.frac (966228877156551617730273153047578538407721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6405538115512589941459992511310805902681 : Int) * 966228877156551617730273153047578538407721 + (-153827776076894238692800121590932604571193 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082F02LogArgument.num = (966228877156551617730273153047578538407721 : Int) ∧ q11EdgeS001G030082F02LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (6405538115512589941459992511310805902681) (-153827776076894238692800121590932604571193) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 966228877156551617730273153047578538407721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (966228877156551617730273153047578538407721 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 966228877156551617730273153047578538407721 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40234709613440722488007594507218025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40234709613440722488007594507218025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40234709613440722488007594507218025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1287510707630103119616243024230976800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (966228877156551617730273153047578538407721 : Int) * 1 * (1287510707630103119616243024230976800000000 : Int) = (966228877156551617730273153047578538407721 : Int) * 40234709613440722488007594507218025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082F02LogArgument / pow2z (5 : Int)) = N3.frac (966228877156551617730273153047578538407721) (1287510707630103119616243024230976800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1287510707630103119616243024230976800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287510707630103119616243024230976799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (966228877156551617730273153047578538407721 : Int) * 3 ≤ (4 : Int) * 1287510707630103119616243024230976800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2251356199050757625274152637781171584776837 rfl
  have hBridge42 : (q11EdgeS001G030082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1287510707630103119616243024230976800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287510707630103119616243024230976799999999 rfl
  have hInt45 : (2 : Int) * 1287510707630103119616243024230976800000000 ≤ (966228877156551617730273153047578538407721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323665216209448613958333410680782015223163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G030082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 966228877156551617730273153047578538407721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G030082F02LogDown_exact : rdn (q11EdgeS001G030082F02LogArgument / pow2z q11EdgeS001G030082F02LogK) = q11EdgeS001G030082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G030082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F02LogArgument = N3.frac (966228877156551617730273153047578538407721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1287510707630103119616243024230976800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (966228877156551617730273153047578538407721 : Int) * 1 * (1287510707630103119616243024230976800000000 : Int) = (966228877156551617730273153047578538407721 : Int) * 40234709613440722488007594507218025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F02LogArgument / pow2z q11EdgeS001G030082F02LogK) = N3.frac (966228877156551617730273153047578538407721) (1287510707630103119616243024230976800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1287510707630103119616243024230976800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825142563266 : Int) * 1287510707630103119616243024230976800000000 ≤ (966228877156551617730273153047578538407721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252019289528961757715108748898023076458496 rfl
  have hInt18 : (966228877156551617730273153047578538407721 : Int) * 1099511627776 < ((825142563266 : Int)+1) * 1287510707630103119616243024230976800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1035491418101141361901134275332953723541503 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082F02LogArgument / pow2z q11EdgeS001G030082F02LogK)) = N3.frac (825142563266) 1099511627776 := root129_rdn_cert (825142563266 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082F02LogDown = N3.frac (412571281633) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825142563266 : Int) * 549755813888 = (412571281633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082F02LogArgument / pow2z q11EdgeS001G030082F02LogK)) = q11EdgeS001G030082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082F02LogUp_exact : rup (q11EdgeS001G030082F02LogArgument / pow2z q11EdgeS001G030082F02LogK) = q11EdgeS001G030082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G030082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F02LogArgument = N3.frac (966228877156551617730273153047578538407721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1287510707630103119616243024230976800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (966228877156551617730273153047578538407721 : Int) * 1 * (1287510707630103119616243024230976800000000 : Int) = (966228877156551617730273153047578538407721 : Int) * 40234709613440722488007594507218025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F02LogArgument / pow2z q11EdgeS001G030082F02LogK) = N3.frac (966228877156551617730273153047578538407721) (1287510707630103119616243024230976800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1287510707630103119616243024230976800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825142563267 : Int)-1) * 1287510707630103119616243024230976800000000 < (966228877156551617730273153047578538407721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252019289528961757715108748898023076458495 rfl
  have hInt18 : (966228877156551617730273153047578538407721 : Int) * 1099511627776 ≤ (825142563267 : Int) * 1287510707630103119616243024230976800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1035491418101141361901134275332953723541504 rfl
  have hBridge19 : (rup (q11EdgeS001G030082F02LogArgument / pow2z q11EdgeS001G030082F02LogK)) = N3.frac (825142563267) 1099511627776 := root129_rup_cert (825142563267 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082F02LogUp = N3.frac (825142563267) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825142563267 : Int) * 1099511627776 = (825142563267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082F02LogArgument / pow2z q11EdgeS001G030082F02LogK)) = q11EdgeS001G030082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082F02LogY_exact : logCoordinate q11EdgeS001G030082F02LogDown = q11EdgeS001G030082F02LogY := by
  have hBridge1 : q11EdgeS001G030082F02LogDown = N3.frac (412571281633) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((412571281633 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137184532255 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082F02LogDown - (1 : Rat)) = N3.frac (-137184532255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((412571281633 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (962327095521 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082F02LogDown + (1 : Rat)) = N3.frac (962327095521) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-137184532255 : Int) * 549755813888 * (962327095521 : Int) = (-137184532255 : Int) * 549755813888 * (962327095521 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082F02LogDown - (1 : Rat)) / (q11EdgeS001G030082F02LogDown + (1 : Rat))) = N3.frac (-137184532255) (962327095521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082F02LogDown = ((q11EdgeS001G030082F02LogDown - (1 : Rat)) / (q11EdgeS001G030082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082F02LogDown = N3.frac (-137184532255) (962327095521) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt23 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-137184532255 : Int) * 962327095521 = (-137184532255 : Int) * 962327095521 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082F02LogDown = q11EdgeS001G030082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082F02LogH0 : Rat := ((17602110602043138437270822786254752272340695786168946329615463712223693470936722968199590262638158531354678736962598578484 : Rat) / 17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159)
def q11EdgeS001G030082F02LogH1 : Rat := ((6370455386081014003368011449434633473073250196418484974077438662441529130581201761440873495334853 : Rat) / 18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599)
def q11EdgeS001G030082F02LogH2 : Rat := ((20685420239511821615021131387344609548933288506379886984605692246183212064 : Rat) / 101923835724105116418469267740529911680529970132409979705683541296144937195)
def q11EdgeS001G030082F02LogH3 : Rat := ((3195106807263423457031176989818319087316519879997 : Rat) / 22012041692730484653326041447472205990015756509679)
def q11EdgeS001G030082F02LogH4 : Rat := ((383562377389738172568188 : Rat) / 3395602608837574146958617)
def q11EdgeS001G030082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082F02LogP1 : Rat := ((18819595890023135385025 : Rat) / 926073438773883858261441)
def q11EdgeS001G030082F02LogP2 : Rat := ((354177189463775689293860650340540254994250625 : Rat) / 857612014002486415064650965485930103507107396481)
def q11EdgeS001G030082F02LogP3 : Rat := ((6665471579172418291761973721243606719783676332045734917370721890625 : Rat) / 794211706941078829234825462913220091017116650382415426278053568541389121)
def q11EdgeS001G030082F02LogP4 : Rat := ((125441481536459261136361810170644452760112159650940060779631385122361737742851805312890625 : Rat) / 735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361)
def q11EdgeS001G030082F02LogP5 : Rat := ((2360757990361961733007763865822037291321509776072841021260409779073139780491011607685565521226961315205087890625 : Rat) / 681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201)
def q11EdgeS001G030082F02LogP6 : Rat := ((44428511372755251687908059411122375347531093321239890444069557207433143213352276510398864832704178732291117133933069626438574462890625 : Rat) / 630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641)
theorem q11EdgeS001G030082F02LogH6_exact : hsum (q11EdgeS001G030082F02LogY ^ 2) 6 0 = q11EdgeS001G030082F02LogH6 := by
  have hBridge1 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt2 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge6 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge8 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082F02LogH5_exact : hsum (q11EdgeS001G030082F02LogY ^ 2) 5 1 = q11EdgeS001G030082F02LogH5 := by
  have hBridge1 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt2 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge6 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge8 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18819595890023135385025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 926073438773883858261441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH6)) = q11EdgeS001G030082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 5 0 q11EdgeS001G030082F02LogH6 q11EdgeS001G030082F02LogH5 q11EdgeS001G030082F02LogH6_exact hBridge32
theorem q11EdgeS001G030082F02LogH4_exact : hsum (q11EdgeS001G030082F02LogY ^ 2) 4 2 = q11EdgeS001G030082F02LogH4 := by
  have hBridge1 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt2 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge6 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge8 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F02LogH4 = N3.frac (383562377389738172568188) (3395602608837574146958617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10186807826512722440875851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18819595890023135385025 : Int) * (1 : Int) * (10186807826512722440875851 : Int) = (18819595890023135385025 : Int) * 926073438773883858261441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH5) = N3.frac (18819595890023135385025) (10186807826512722440875851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10186807826512722440875851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3395602608837574146958617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10186807826512722440875851 + (18819595890023135385025 : Int) * 9) * (3395602608837574146958617 : Int) = (383562377389738172568188 : Int) * 9 * 10186807826512722440875851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH5)) = N3.frac (383562377389738172568188) (3395602608837574146958617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3395602608837574146958617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3395602608837574146958617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (383562377389738172568188 : Int) * 3395602608837574146958617 = (383562377389738172568188 : Int) * 3395602608837574146958617 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH5)) = q11EdgeS001G030082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 4 1 q11EdgeS001G030082F02LogH5 q11EdgeS001G030082F02LogH4 q11EdgeS001G030082F02LogH5_exact hBridge32
theorem q11EdgeS001G030082F02LogH3_exact : hsum (q11EdgeS001G030082F02LogY ^ 2) 3 3 = q11EdgeS001G030082F02LogH3 := by
  have hBridge1 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt2 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge6 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge8 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F02LogH3 = N3.frac (3195106807263423457031176989818319087316519879997) (22012041692730484653326041447472205990015756509679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F02LogH4 = N3.frac (383562377389738172568188) (3395602608837574146958617) := rfl
  have hInt19 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3395602608837574146958617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3144577384675783521903720206781743712859393787097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18819595890023135385025 : Int) * (383562377389738172568188 : Int) * (3144577384675783521903720206781743712859393787097 : Int) = (7218488941091419303922397576653624922446584700 : Int) * 926073438773883858261441 * 3395602608837574146958617 := rfl
  have hBridge23 : ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH4) = N3.frac (7218488941091419303922397576653624922446584700) (3144577384675783521903720206781743712859393787097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3144577384675783521903720206781743712859393787097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22012041692730484653326041447472205990015756509679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3144577384675783521903720206781743712859393787097 + (7218488941091419303922397576653624922446584700 : Int) * 7) * (22012041692730484653326041447472205990015756509679 : Int) = (3195106807263423457031176989818319087316519879997 : Int) * 7 * 3144577384675783521903720206781743712859393787097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH4)) = N3.frac (3195106807263423457031176989818319087316519879997) (22012041692730484653326041447472205990015756509679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22012041692730484653326041447472205990015756509679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22012041692730484653326041447472205990015756509679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3195106807263423457031176989818319087316519879997 : Int) * 22012041692730484653326041447472205990015756509679 = (3195106807263423457031176989818319087316519879997 : Int) * 22012041692730484653326041447472205990015756509679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH4)) = q11EdgeS001G030082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 3 2 q11EdgeS001G030082F02LogH4 q11EdgeS001G030082F02LogH3 q11EdgeS001G030082F02LogH4_exact hBridge32
theorem q11EdgeS001G030082F02LogH2_exact : hsum (q11EdgeS001G030082F02LogY ^ 2) 2 4 = q11EdgeS001G030082F02LogH2 := by
  have hBridge1 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt2 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge6 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge8 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F02LogH2 = N3.frac (20685420239511821615021131387344609548933288506379886984605692246183212064) (101923835724105116418469267740529911680529970132409979705683541296144937195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F02LogH3 = N3.frac (3195106807263423457031176989818319087316519879997) (22012041692730484653326041447472205990015756509679) := rfl
  have hInt19 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22012041692730484653326041447472205990015756509679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20384767144821023283693853548105982336105994026481995941136708259228987439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18819595890023135385025 : Int) * (3195106807263423457031176989818319087316519879997 : Int) * (20384767144821023283693853548105982336105994026481995941136708259228987439 : Int) = (60130618938159666265455567847725442565458895979578208693796797390844925 : Int) * 926073438773883858261441 * 22012041692730484653326041447472205990015756509679 := rfl
  have hBridge23 : ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH3) = N3.frac (60130618938159666265455567847725442565458895979578208693796797390844925) (20384767144821023283693853548105982336105994026481995941136708259228987439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20384767144821023283693853548105982336105994026481995941136708259228987439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101923835724105116418469267740529911680529970132409979705683541296144937195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20384767144821023283693853548105982336105994026481995941136708259228987439 + (60130618938159666265455567847725442565458895979578208693796797390844925 : Int) * 5) * (101923835724105116418469267740529911680529970132409979705683541296144937195 : Int) = (20685420239511821615021131387344609548933288506379886984605692246183212064 : Int) * 5 * 20384767144821023283693853548105982336105994026481995941136708259228987439 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH3)) = N3.frac (20685420239511821615021131387344609548933288506379886984605692246183212064) (101923835724105116418469267740529911680529970132409979705683541296144937195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101923835724105116418469267740529911680529970132409979705683541296144937195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101923835724105116418469267740529911680529970132409979705683541296144937195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20685420239511821615021131387344609548933288506379886984605692246183212064 : Int) * 101923835724105116418469267740529911680529970132409979705683541296144937195 = (20685420239511821615021131387344609548933288506379886984605692246183212064 : Int) * 101923835724105116418469267740529911680529970132409979705683541296144937195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH3)) = q11EdgeS001G030082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 2 3 q11EdgeS001G030082F02LogH3 q11EdgeS001G030082F02LogH2 q11EdgeS001G030082F02LogH3_exact hBridge32
theorem q11EdgeS001G030082F02LogH1_exact : hsum (q11EdgeS001G030082F02LogY ^ 2) 1 5 = q11EdgeS001G030082F02LogH1 := by
  have hBridge1 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt2 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge6 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge8 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F02LogH1 = N3.frac (6370455386081014003368011449434633473073250196418484974077438662441529130581201761440873495334853) (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F02LogH2 = N3.frac (20685420239511821615021131387344609548933288506379886984605692246183212064) (101923835724105116418469267740529911680529970132409979705683541296144937195) := rfl
  have hInt19 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101923835724105116418469267740529911680529970132409979705683541296144937195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18819595890023135385025 : Int) * (20685420239511821615021131387344609548933288506379886984605692246183212064 : Int) * (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 : Int) = (77858249944583611766821976046304648615783400042624804616356856984235856976914984531558372988320 : Int) * 926073438773883858261441 * 101923835724105116418469267740529911680529970132409979705683541296144937195 := rfl
  have hBridge23 : ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH2) = N3.frac (77858249944583611766821976046304648615783400042624804616356856984235856976914984531558372988320) (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 + (77858249944583611766821976046304648615783400042624804616356856984235856976914984531558372988320 : Int) * 3) * (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 : Int) = (6370455386081014003368011449434633473073250196418484974077438662441529130581201761440873495334853 : Int) * 3 * 18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH2)) = N3.frac (6370455386081014003368011449434633473073250196418484974077438662441529130581201761440873495334853) (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6370455386081014003368011449434633473073250196418484974077438662441529130581201761440873495334853 : Int) * 18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 = (6370455386081014003368011449434633473073250196418484974077438662441529130581201761440873495334853 : Int) * 18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH2)) = q11EdgeS001G030082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 1 4 q11EdgeS001G030082F02LogH2 q11EdgeS001G030082F02LogH1 q11EdgeS001G030082F02LogH2_exact hBridge32
theorem q11EdgeS001G030082F02LogH0_exact : hsum (q11EdgeS001G030082F02LogY ^ 2) 0 6 = q11EdgeS001G030082F02LogH0 := by
  have hBridge1 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt2 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge6 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge8 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F02LogH0 = N3.frac (17602110602043138437270822786254752272340695786168946329615463712223693470936722968199590262638158531354678736962598578484) (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F02LogH1 = N3.frac (6370455386081014003368011449434633473073250196418484974077438662441529130581201761440873495334853) (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599) := rfl
  have hInt19 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18819595890023135385025 : Int) * (6370455386081014003368011449434633473073250196418484974077438662441529130581201761440873495334853 : Int) * (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 : Int) = (119889396001465997282958643716063306525157043629428315151496819719314157678822663763859172915591876499641059365456776325 : Int) * 926073438773883858261441 * 18877791408409291174803568420164986473372400389127580508383245416371879820812860330727945367039599 := rfl
  have hBridge23 : ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH1) = N3.frac (119889396001465997282958643716063306525157043629428315151496819719314157678822663763859172915591876499641059365456776325) (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 + (119889396001465997282958643716063306525157043629428315151496819719314157678822663763859172915591876499641059365456776325 : Int) * 1) * (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 : Int) = (17602110602043138437270822786254752272340695786168946329615463712223693470936722968199590262638158531354678736962598578484 : Int) * 1 * 17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH1)) = N3.frac (17602110602043138437270822786254752272340695786168946329615463712223693470936722968199590262638158531354678736962598578484) (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17602110602043138437270822786254752272340695786168946329615463712223693470936722968199590262638158531354678736962598578484 : Int) * 17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 = (17602110602043138437270822786254752272340695786168946329615463712223693470936722968199590262638158531354678736962598578484 : Int) * 17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082F02LogY ^ 2) * q11EdgeS001G030082F02LogH1)) = q11EdgeS001G030082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 0 5 q11EdgeS001G030082F02LogH1 q11EdgeS001G030082F02LogH0 q11EdgeS001G030082F02LogH1_exact hBridge32
theorem q11EdgeS001G030082F02LogP0_exact : (q11EdgeS001G030082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082F02LogP0 := by
  have hBridge1 : q11EdgeS001G030082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082F02LogP1_exact : (q11EdgeS001G030082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082F02LogP1 := by
  have hBridge1 : q11EdgeS001G030082F02LogP1 = N3.frac (18819595890023135385025) (926073438773883858261441) := rfl
  have hBridge2 : q11EdgeS001G030082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt4 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge8 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge10 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18819595890023135385025 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 1 * 926073438773883858261441 := rfl
  have hBridge15 : (q11EdgeS001G030082F02LogP0 * (q11EdgeS001G030082F02LogY ^ 2)) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18819595890023135385025 : Int) * 926073438773883858261441 = (18819595890023135385025 : Int) * 926073438773883858261441 := rfl
  have hBridge19 : (q11EdgeS001G030082F02LogP0 * (q11EdgeS001G030082F02LogY ^ 2)) = q11EdgeS001G030082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 0 q11EdgeS001G030082F02LogP0 q11EdgeS001G030082F02LogP1 q11EdgeS001G030082F02LogP0_exact hBridge19
theorem q11EdgeS001G030082F02LogP2_exact : (q11EdgeS001G030082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082F02LogP2 := by
  have hBridge1 : q11EdgeS001G030082F02LogP2 = N3.frac (354177189463775689293860650340540254994250625) (857612014002486415064650965485930103507107396481) := rfl
  have hBridge2 : q11EdgeS001G030082F02LogP1 = N3.frac (18819595890023135385025) (926073438773883858261441) := rfl
  have hBridge3 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt4 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge8 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge10 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge9.trans hBridge8
  have hInt11 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (857612014002486415064650965485930103507107396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18819595890023135385025 : Int) * (18819595890023135385025 : Int) * (857612014002486415064650965485930103507107396481 : Int) = (354177189463775689293860650340540254994250625 : Int) * 926073438773883858261441 * 926073438773883858261441 := rfl
  have hBridge15 : (q11EdgeS001G030082F02LogP1 * (q11EdgeS001G030082F02LogY ^ 2)) = N3.frac (354177189463775689293860650340540254994250625) (857612014002486415064650965485930103507107396481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857612014002486415064650965485930103507107396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (857612014002486415064650965485930103507107396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (354177189463775689293860650340540254994250625 : Int) * 857612014002486415064650965485930103507107396481 = (354177189463775689293860650340540254994250625 : Int) * 857612014002486415064650965485930103507107396481 := rfl
  have hBridge19 : (q11EdgeS001G030082F02LogP1 * (q11EdgeS001G030082F02LogY ^ 2)) = q11EdgeS001G030082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 1 q11EdgeS001G030082F02LogP1 q11EdgeS001G030082F02LogP2 q11EdgeS001G030082F02LogP1_exact hBridge19
theorem q11EdgeS001G030082F02LogP3_exact : (q11EdgeS001G030082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082F02LogP3 := by
  have hBridge1 : q11EdgeS001G030082F02LogP3 = N3.frac (6665471579172418291761973721243606719783676332045734917370721890625) (794211706941078829234825462913220091017116650382415426278053568541389121) := rfl
  have hBridge2 : q11EdgeS001G030082F02LogP2 = N3.frac (354177189463775689293860650340540254994250625) (857612014002486415064650965485930103507107396481) := rfl
  have hBridge3 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt4 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge8 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge10 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge9.trans hBridge8
  have hInt11 : (857612014002486415064650965485930103507107396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (794211706941078829234825462913220091017116650382415426278053568541389121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354177189463775689293860650340540254994250625 : Int) * (18819595890023135385025 : Int) * (794211706941078829234825462913220091017116650382415426278053568541389121 : Int) = (6665471579172418291761973721243606719783676332045734917370721890625 : Int) * 857612014002486415064650965485930103507107396481 * 926073438773883858261441 := rfl
  have hBridge15 : (q11EdgeS001G030082F02LogP2 * (q11EdgeS001G030082F02LogY ^ 2)) = N3.frac (6665471579172418291761973721243606719783676332045734917370721890625) (794211706941078829234825462913220091017116650382415426278053568541389121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (794211706941078829234825462913220091017116650382415426278053568541389121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (794211706941078829234825462913220091017116650382415426278053568541389121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6665471579172418291761973721243606719783676332045734917370721890625 : Int) * 794211706941078829234825462913220091017116650382415426278053568541389121 = (6665471579172418291761973721243606719783676332045734917370721890625 : Int) * 794211706941078829234825462913220091017116650382415426278053568541389121 := rfl
  have hBridge19 : (q11EdgeS001G030082F02LogP2 * (q11EdgeS001G030082F02LogY ^ 2)) = q11EdgeS001G030082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 2 q11EdgeS001G030082F02LogP2 q11EdgeS001G030082F02LogP3 q11EdgeS001G030082F02LogP2_exact hBridge19
theorem q11EdgeS001G030082F02LogP4_exact : (q11EdgeS001G030082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082F02LogP4 := by
  have hBridge1 : q11EdgeS001G030082F02LogP4 = N3.frac (125441481536459261136361810170644452760112159650940060779631385122361737742851805312890625) (735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361) := rfl
  have hBridge2 : q11EdgeS001G030082F02LogP3 = N3.frac (6665471579172418291761973721243606719783676332045734917370721890625) (794211706941078829234825462913220091017116650382415426278053568541389121) := rfl
  have hBridge3 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt4 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge8 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge10 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge9.trans hBridge8
  have hInt11 : (794211706941078829234825462913220091017116650382415426278053568541389121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6665471579172418291761973721243606719783676332045734917370721890625 : Int) * (18819595890023135385025 : Int) * (735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361 : Int) = (125441481536459261136361810170644452760112159650940060779631385122361737742851805312890625 : Int) * 794211706941078829234825462913220091017116650382415426278053568541389121 * 926073438773883858261441 := rfl
  have hBridge15 : (q11EdgeS001G030082F02LogP3 * (q11EdgeS001G030082F02LogY ^ 2)) = N3.frac (125441481536459261136361810170644452760112159650940060779631385122361737742851805312890625) (735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125441481536459261136361810170644452760112159650940060779631385122361737742851805312890625 : Int) * 735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361 = (125441481536459261136361810170644452760112159650940060779631385122361737742851805312890625 : Int) * 735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361 := rfl
  have hBridge19 : (q11EdgeS001G030082F02LogP3 * (q11EdgeS001G030082F02LogY ^ 2)) = q11EdgeS001G030082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 3 q11EdgeS001G030082F02LogP3 q11EdgeS001G030082F02LogP4 q11EdgeS001G030082F02LogP3_exact hBridge19
theorem q11EdgeS001G030082F02LogP5_exact : (q11EdgeS001G030082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082F02LogP5 := by
  have hBridge1 : q11EdgeS001G030082F02LogP5 = N3.frac (2360757990361961733007763865822037291321509776072841021260409779073139780491011607685565521226961315205087890625) (681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201) := rfl
  have hBridge2 : q11EdgeS001G030082F02LogP4 = N3.frac (125441481536459261136361810170644452760112159650940060779631385122361737742851805312890625) (735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361) := rfl
  have hBridge3 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt4 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge8 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge10 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge9.trans hBridge8
  have hInt11 : (735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125441481536459261136361810170644452760112159650940060779631385122361737742851805312890625 : Int) * (18819595890023135385025 : Int) * (681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201 : Int) = (2360757990361961733007763865822037291321509776072841021260409779073139780491011607685565521226961315205087890625 : Int) * 735498366561400954862476691694739732728794820355620019807139431806696616395306246651738131183361 * 926073438773883858261441 := rfl
  have hBridge15 : (q11EdgeS001G030082F02LogP4 * (q11EdgeS001G030082F02LogY ^ 2)) = N3.frac (2360757990361961733007763865822037291321509776072841021260409779073139780491011607685565521226961315205087890625) (681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2360757990361961733007763865822037291321509776072841021260409779073139780491011607685565521226961315205087890625 : Int) * 681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201 = (2360757990361961733007763865822037291321509776072841021260409779073139780491011607685565521226961315205087890625 : Int) * 681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201 := rfl
  have hBridge19 : (q11EdgeS001G030082F02LogP4 * (q11EdgeS001G030082F02LogY ^ 2)) = q11EdgeS001G030082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 4 q11EdgeS001G030082F02LogP4 q11EdgeS001G030082F02LogP5 q11EdgeS001G030082F02LogP4_exact hBridge19
theorem q11EdgeS001G030082F02LogP6_exact : (q11EdgeS001G030082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082F02LogP6 := by
  have hBridge1 : q11EdgeS001G030082F02LogP6 = N3.frac (44428511372755251687908059411122375347531093321239890444069557207433143213352276510398864832704178732291117133933069626438574462890625) (630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641) := rfl
  have hBridge2 : q11EdgeS001G030082F02LogP5 = N3.frac (2360757990361961733007763865822037291321509776072841021260409779073139780491011607685565521226961315205087890625) (681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201) := rfl
  have hBridge3 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hInt4 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge8 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge10 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge9.trans hBridge8
  have hInt11 : (681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2360757990361961733007763865822037291321509776072841021260409779073139780491011607685565521226961315205087890625 : Int) * (18819595890023135385025 : Int) * (630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641 : Int) = (44428511372755251687908059411122375347531093321239890444069557207433143213352276510398864832704178732291117133933069626438574462890625 : Int) * 681125501534091134025501200358650219447358652306734468095998710097573219997061050822171341158022077461884584841447083201 * 926073438773883858261441 := rfl
  have hBridge15 : (q11EdgeS001G030082F02LogP5 * (q11EdgeS001G030082F02LogY ^ 2)) = N3.frac (44428511372755251687908059411122375347531093321239890444069557207433143213352276510398864832704178732291117133933069626438574462890625) (630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44428511372755251687908059411122375347531093321239890444069557207433143213352276510398864832704178732291117133933069626438574462890625 : Int) * 630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641 = (44428511372755251687908059411122375347531093321239890444069557207433143213352276510398864832704178732291117133933069626438574462890625 : Int) * 630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641 := rfl
  have hBridge19 : (q11EdgeS001G030082F02LogP5 * (q11EdgeS001G030082F02LogY ^ 2)) = q11EdgeS001G030082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02LogY ^ 2) 5 q11EdgeS001G030082F02LogP5 q11EdgeS001G030082F02LogP6 q11EdgeS001G030082F02LogP5_exact hBridge19
def q11EdgeS001G030082F02LogPositive : QI := ⟨((3494985387487 : Rat) / 1099511627776), ((3494985387535 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082F02LogPositive_exact : logPos q11EdgeS001G030082F02LogArgument q11EdgeS001G030082F02LogK = q11EdgeS001G030082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082F02LogArgument q11EdgeS001G030082F02LogK q11EdgeS001G030082F02LogDown q11EdgeS001G030082F02LogUp q11EdgeS001G030082F02LogY q11EdgeS001G030082F02LogH0 q11EdgeS001G030082F02LogP6 q11EdgeS001G030082F02LogPositive
    q11EdgeS001G030082F02LogDown_exact q11EdgeS001G030082F02LogUp_exact q11EdgeS001G030082F02LogY_exact q11EdgeS001G030082F02LogH0_exact q11EdgeS001G030082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F02LogDown = N3.frac (412571281633) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G030082F02LogUp = N3.frac (825142563267) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082F02LogY = N3.frac (-137184532255) (962327095521) := rfl
  have hBridge7 : q11EdgeS001G030082F02LogH0 = N3.frac (17602110602043138437270822786254752272340695786168946329615463712223693470936722968199590262638158531354678736962598578484) (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159) := rfl
  have hBridge8 : q11EdgeS001G030082F02LogP6 = N3.frac (44428511372755251687908059411122375347531093321239890444069557207433143213352276510398864832704178732291117133933069626438574462890625) (630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (412571281633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412571281632 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (962327095521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962327095520 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-137184532255 : Int) * 1 < (0 : Int) * 962327095521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137184532254 rfl
  have hBridge16 : q11EdgeS001G030082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G030082F02LogY) = N3.frac (137184532255) (962327095521) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-137184532255) (962327095521))
  have hInt18 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-137184532255 : Int) * (17602110602043138437270822786254752272340695786168946329615463712223693470936722968199590262638158531354678736962598578484 : Int) * (16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839 : Int) = (-2414737309642064393849209482691354033751956725426836400634496443376333314738951777094976029662668380438429354036008265418655447001420 : Int) * 962327095521 * 17482221206041672439987864142538688965815538742539518014463966892504379313257900304435731089722566654855037677597141802159 := rfl
  have hBridge22 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogH0) = N3.frac (-2414737309642064393849209482691354033751956725426836400634496443376333314738951777094976029662668380438429354036008265418655447001420) (16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2414737309642064393849209482691354033751956725426836400634496443376333314738951777094976029662668380438429354036008265418655447001420 : Int) * (16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839 : Int) = (-4829474619284128787698418965382708067503913450853672801268992886752666629477903554189952059325336760876858708072016530837310894002840 : Int) * 1 * 16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogH0)) = N3.frac (-4829474619284128787698418965382708067503913450853672801268992886752666629477903554189952059325336760876858708072016530837310894002840) (16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (607009213268440444053202979747292846217767287255947784253177908411214418368298364445504369255943158158012253513790014011391683817579970838036722116764420961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137184532255 : Int) * (44428511372755251687908059411122375347531093321239890444069557207433143213352276510398864832704178732291117133933069626438574462890625 : Int) * (607009213268440444053202979747292846217767287255947784253177908411214418368298364445504369255943158158012253513790014011391683817579970838036722116764420961 : Int) = (6094904551457377153400466369759573806615596106343048827217126444186679760908159723618491915557491586173275768510024345179323419180638245849609375 : Int) * 962327095521 * 630772235442262081779776173859086301251014161982178633202116002473059309506228195926208935412328074175433382002394125656562069833969636337152641 := rfl
  have hBridge32 : ((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) = N3.frac (6094904551457377153400466369759573806615596106343048827217126444186679760908159723618491915557491586173275768510024345179323419180638245849609375) (607009213268440444053202979747292846217767287255947784253177908411214418368298364445504369255943158158012253513790014011391683817579970838036722116764420961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (962327095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-137184532255 : Int) * (-137184532255 : Int) * (926073438773883858261441 : Int) = (18819595890023135385025 : Int) * 962327095521 * 962327095521 := rfl
  have hBridge37 : (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) = N3.frac (18819595890023135385025) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G030082F02LogY ^ 2) = (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogY) := pow_two q11EdgeS001G030082F02LogY
  have hBridge39 : (q11EdgeS001G030082F02LogY ^ 2) = N3.frac (18819595890023135385025) (926073438773883858261441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 926073438773883858261441 - (18819595890023135385025 : Int) * 1) * (926073438773883858261441 : Int) = (907253842883860722876416 : Int) * 1 * 926073438773883858261441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2)) = N3.frac (907253842883860722876416) (926073438773883858261441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (607009213268440444053202979747292846217767287255947784253177908411214418368298364445504369255943158158012253513790014011391683817579970838036722116764420961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (926073438773883858261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (594673616957247465238692915174355122261528805680568781015517760649821771478743613692786491647031632471364039686572562065829504763577303005366477721945767936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (907253842883860722876416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6094904551457377153400466369759573806615596106343048827217126444186679760908159723618491915557491586173275768510024345179323419180638245849609375 : Int) * 926073438773883858261441 * (594673616957247465238692915174355122261528805680568781015517760649821771478743613692786491647031632471364039686572562065829504763577303005366477721945767936 : Int) = (6094904551457377153400466369759573806615596106343048827217126444186679760908159723618491915557491586173275768510024345179323419180638245849609375 : Int) * 607009213268440444053202979747292846217767287255947784253177908411214418368298364445504369255943158158012253513790014011391683817579970838036722116764420961 * (907253842883860722876416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) / ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2))) = N3.frac (6094904551457377153400466369759573806615596106343048827217126444186679760908159723618491915557491586173275768510024345179323419180638245849609375) (594673616957247465238692915174355122261528805680568781015517760649821771478743613692786491647031632471364039686572562065829504763577303005366477721945767936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (594673616957247465238692915174355122261528805680568781015517760649821771478743613692786491647031632471364039686572562065829504763577303005366477721945767936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (297336808478623732619346457587177561130764402840284390507758880324910885739371806846393245823515816235682019843286281032914752381788651502683238860972883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6094904551457377153400466369759573806615596106343048827217126444186679760908159723618491915557491586173275768510024345179323419180638245849609375 : Int) * (297336808478623732619346457587177561130764402840284390507758880324910885739371806846393245823515816235682019843286281032914752381788651502683238860972883968 : Int) = (6094904551457377153400466369759573806615596106343048827217126444186679760908159723618491915557491586173275768510024345179323419180638245849609375 : Int) * 1 * 594673616957247465238692915174355122261528805680568781015517760649821771478743613692786491647031632471364039686572562065829504763577303005366477721945767936 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) / ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2)))) = N3.frac (6094904551457377153400466369759573806615596106343048827217126444186679760908159723618491915557491586173275768510024345179323419180638245849609375) (297336808478623732619346457587177561130764402840284390507758880324910885739371806846393245823515816235682019843286281032914752381788651502683238860972883968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G030082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G030082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G030082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G030082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((825142563267 : Int) * 549755813888 - (412571281633 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G030082F02LogUp - q11EdgeS001G030082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825142563266 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (412571281633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (825142563266 : Int) = (1 : Int) * 1099511627776 * (412571281633 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G030082F02LogUp - q11EdgeS001G030082F02LogDown) / q11EdgeS001G030082F02LogDown) = N3.frac (1) (825142563266) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (297336808478623732619346457587177561130764402840284390507758880324910885739371806846393245823515816235682019843286281032914752381788651502683238860972883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4829474619284128787698418965382708067503913450853672801268992886752666629477903554189952059325336760876858708072016530837310894002840 : Int) * 297336808478623732619346457587177561130764402840284390507758880324910885739371806846393245823515816235682019843286281032914752381788651502683238860972883968 - (6094904551457377153400466369759573806615596106343048827217126444186679760908159723618491915557491586173275768510024345179323419180638245849609375 : Int) * 16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839) * (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 : Int) = (-938905587378957391575166926910209819040599256832748267801647431685482985364780681520595599562359234906629269914390914250503384790110413349574512903389922005 : Int) * 16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839 * 297336808478623732619346457587177561130764402840284390507758880324910885739371806846393245823515816235682019843286281032914752381788651502683238860972883968 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) / ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2))))) = N3.frac (-938905587378957391575166926910209819040599256832748267801647431685482985364780681520595599562359234906629269914390914250503384790110413349574512903389922005) (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G030082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-938905587378957391575166926910209819040599256832748267801647431685482985364780681520595599562359234906629269914390914250503384790110413349574512903389922005 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648) * (311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000 : Int) = (991486910693342123586544664022145644299193263219731800227315785063902307965492329094366854657756257569136620247213416030870592159327144216489633256831206347450968928429883 : Int) * 3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) / ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2))))) + ((q11EdgeS001G030082F02LogK : Rat) * L2.lo)) = N3.frac (991486910693342123586544664022145644299193263219731800227315785063902307965492329094366854657756257569136620247213416030870592159327144216489633256831206347450968928429883) (311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (297336808478623732619346457587177561130764402840284390507758880324910885739371806846393245823515816235682019843286281032914752381788651502683238860972883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4829474619284128787698418965382708067503913450853672801268992886752666629477903554189952059325336760876858708072016530837310894002840 : Int) * 297336808478623732619346457587177561130764402840284390507758880324910885739371806846393245823515816235682019843286281032914752381788651502683238860972883968 + (6094904551457377153400466369759573806615596106343048827217126444186679760908159723618491915557491586173275768510024345179323419180638245849609375 : Int) * 16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839) * (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 : Int) = (-938905587244869491443104629535399558905888633087205153462100357486706203592673726780616085642752412764364455018578847343282849196165298127600471494698515755 : Int) * 16823615156465716336462794476777599695844478655157902978422366127375643370300351807974618772384917822655973281577078680802846077029839 * 297336808478623732619346457587177561130764402840284390507758880324910885739371806846393245823515816235682019843286281032914752381788651502683238860972883968 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) / ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2))))) = N3.frac (-938905587244869491443104629535399558905888633087205153462100357486706203592673726780616085642752412764364455018578847343282849196165298127600471494698515755) (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825142563266 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-938905587244869491443104629535399558905888633087205153462100357486706203592673726780616085642752412764364455018578847343282849196165298127600471494698515755 : Int) * 825142563266 + (1 : Int) * 3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648) * (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 : Int) = (-938905587240905685624726928528204826950769315757338278055870053211967091938711675566953042239092776122053457625831605298752196730578077267738617031367114027 : Int) * 3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 * 825142563266 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) / ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2))))) + ((q11EdgeS001G030082F02LogUp - q11EdgeS001G030082F02LogDown) / q11EdgeS001G030082F02LogDown)) = N3.frac (-938905587240905685624726928528204826950769315757338278055870053211967091938711675566953042239092776122053457625831605298752196730578077267738617031367114027) (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G030082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-938905587240905685624726928528204826950769315757338278055870053211967091938711675566953042239092776122053457625831605298752196730578077267738617031367114027 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648) * (311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000 : Int) = (991486910706507760218204507738607712607441210554279296604113405897273616759894999417882999986176124909332032006480524837930232962751319625677542121140630157517914780457157 : Int) * 3270704893264861058812811033458953172438408431243128295585347683574019743133089875310325704058673978592502218276149091362062276199675166529515627470701723648 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) / ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2))))) + ((q11EdgeS001G030082F02LogUp - q11EdgeS001G030082F02LogDown) / q11EdgeS001G030082F02LogDown)) + ((q11EdgeS001G030082F02LogK : Rat) * L2.hi)) = N3.frac (991486910706507760218204507738607712607441210554279296604113405897273616759894999417882999986176124909332032006480524837930232962751319625677542121140630157517914780457157) (311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494985387487 : Int) * 311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000 ≤ (991486910693342123586544664022145644299193263219731800227315785063902307965492329094366854657756257569136620247213416030870592159327144216489633256831206347450968928429883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258233064821941988158141760679361650004278463296602976075512000773092251696209664073007354983563638996518919705246531630618352554392249637256085514220674846339101211230208 rfl
  have hInt115 : (991486910693342123586544664022145644299193263219731800227315785063902307965492329094366854657756257569136620247213416030870592159327144216489633256831206347450968928429883 : Int) * 1099511627776 < ((3494985387487 : Int)+1) * 311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53685660503152335840577553272030826310114430613149707143000313410526269339279406372084436556455775770985030249372789368723829242604359719577909109984125153660898788769791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) / ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2))))) + ((q11EdgeS001G030082F02LogK : Rat) * L2.lo))) = N3.frac (3494985387487) 1099511627776 := root129_rdn_cert (3494985387487 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494985387535 : Int)-1) * 311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000 < (991486910706507760218204507738607712607441210554279296604113405897273616759894999417882999986176124909332032006480524837930232962751319625677542121140630157517914780457157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73823538126157261639308138325318363646850631176441185429570628492245928038548835021599605798887882282183929065589624748319346842300151520452421719954564141698366499192831 rfl
  have hInt119 : (991486910706507760218204507738607712607441210554279296604113405897273616759894999417882999986176124909332032006480524837930232962751319625677542121140630157517914780457157 : Int) * 1099511627776 ≤ (3494985387535 : Int) * 311918725325094323998719313951392476314392893909752683218512314183618521035489070445091791540019414767503949954619320999342181796996609356833994624204800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238095187198937062359411175626074112667542262733311497788941685691372592996940235423492185741131532485320020889029696251022834954696457836381572904250235858301633500807168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) / ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2))))) + ((q11EdgeS001G030082F02LogUp - q11EdgeS001G030082F02LogDown) / q11EdgeS001G030082F02LogDown)) + ((q11EdgeS001G030082F02LogK : Rat) * L2.hi))) = N3.frac (3494985387535) 1099511627776 := root129_rup_cert (3494985387535 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G030082F02LogPositive.lo = N3.frac (3494985387487) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G030082F02LogPositive.hi = N3.frac (3494985387535) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494985387487 : Int) * 1099511627776 = (3494985387487 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) / ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2))))) + ((q11EdgeS001G030082F02LogK : Rat) * L2.lo))) = q11EdgeS001G030082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494985387535 : Int) * 1099511627776 = (3494985387535 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G030082F02LogY * q11EdgeS001G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F02LogY) * q11EdgeS001G030082F02LogP6) / ((1 : Rat) - (q11EdgeS001G030082F02LogY ^ 2))))) + ((q11EdgeS001G030082F02LogUp - q11EdgeS001G030082F02LogDown) / q11EdgeS001G030082F02LogDown)) + ((q11EdgeS001G030082F02LogK : Rat) * L2.hi))) = q11EdgeS001G030082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G030082F02LogValue : QI := ⟨((3494985387487 : Rat) / 1099511627776), ((3494985387535 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082F02LogValue_exact : logI q11EdgeS001G030082F02LogArgument = q11EdgeS001G030082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082F02LogArgument q11EdgeS001G030082F02LogK q11EdgeS001G030082F02LogPositive q11EdgeS001G030082F02LogValue q11EdgeS001G030082F02LogK_exact q11EdgeS001G030082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F02LogArgument = N3.frac (966228877156551617730273153047578538407721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (966228877156551617730273153047578538407721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966228877156551617730273153047578538407720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082F02LogPositive.lo = N3.frac (3494985387487) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G030082F02LogPositive.hi = N3.frac (3494985387535) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G030082F02LogValue.lo = N3.frac (3494985387487) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G030082F02LogValue.hi = N3.frac (3494985387535) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3494985387487 : Int) * 1099511627776 = (3494985387487 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G030082F02LogPositive.lo = q11EdgeS001G030082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3494985387535 : Int) * 1099511627776 = (3494985387535 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G030082F02LogPositive.hi = q11EdgeS001G030082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082F02AtanMagnitude : Rat := ((982656784924090282061 : Rat) / 24789517930000000000)
def q11EdgeS001G030082F02AtanReduced : Rat := ((24789517930000000000 : Rat) / 982656784924090282061)
def q11EdgeS001G030082F02AtanRatio : Rat := ((24789517930000000000 : Rat) / 982656784924090282061)
def q11EdgeS001G030082F02AtanDown : Rat := ((13868709619 : Rat) / 549755813888)
def q11EdgeS001G030082F02AtanUp : Rat := ((27737419239 : Rat) / 1099511627776)
def q11EdgeS001G030082F02AtanIndex : Nat := 0
theorem q11EdgeS001G030082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082F02AtanArgument = q11EdgeS001G030082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082F02AtanArgument = N3.frac (982656784924090282061) (24789517930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (0 : Int) * 24789517930000000000 ≤ (982656784924090282061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982656784924090282061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082F02AtanMagnitude = N3.frac (982656784924090282061) (24789517930000000000) := rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (982656784924090282061 : Int) * 24789517930000000000 = (982656784924090282061 : Int) * 24789517930000000000 := rfl
  have hBridge11 : q11EdgeS001G030082F02AtanArgument = q11EdgeS001G030082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082F02AtanMagnitude = q11EdgeS001G030082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G030082F02AtanMagnitude = N3.frac (982656784924090282061) (24789517930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (1 : Int) * 24789517930000000000 < (982656784924090282061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957867266994090282060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (982656784924090282061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (982656784924090282061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24789517930000000000 * (982656784924090282061 : Int) = (24789517930000000000 : Int) * 1 * (982656784924090282061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082F02AtanMagnitude) = N3.frac (24789517930000000000) (982656784924090282061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082F02AtanReduced = N3.frac (24789517930000000000) (982656784924090282061) := rfl
  have hInt14 : (982656784924090282061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (982656784924090282061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24789517930000000000 : Int) * 982656784924090282061 = (24789517930000000000 : Int) * 982656784924090282061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082F02AtanMagnitude) = q11EdgeS001G030082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082F02AtanIndex_exact : atIdx q11EdgeS001G030082F02AtanReduced = q11EdgeS001G030082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G030082F02AtanReduced = N3.frac (24789517930000000000) (982656784924090282061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (982656784924090282061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982656784924090282060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24789517930000000000 : Int) * 8 < (1 : Int) * 982656784924090282061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784340641484090282060 rfl
  have hBridge13 : q11EdgeS001G030082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082F02AtanIndex]
theorem q11EdgeS001G030082F02AtanRatio_exact : (q11EdgeS001G030082F02AtanReduced - (q11EdgeS001G030082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082F02AtanReduced * ((q11EdgeS001G030082F02AtanIndex : Rat) / 4)) = q11EdgeS001G030082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G030082F02AtanReduced = N3.frac (24789517930000000000) (982656784924090282061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (982656784924090282061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (982656784924090282061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24789517930000000000 : Int) * 1 - (0 : Int) * 982656784924090282061) * (982656784924090282061 : Int) = (24789517930000000000 : Int) * 982656784924090282061 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082F02AtanReduced - ((q11EdgeS001G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (24789517930000000000) (982656784924090282061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (982656784924090282061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24789517930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 982656784924090282061 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082F02AtanReduced * ((q11EdgeS001G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082F02AtanReduced * ((q11EdgeS001G030082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (982656784924090282061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (982656784924090282061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24789517930000000000 : Int) * 1 * (982656784924090282061 : Int) = (24789517930000000000 : Int) * 982656784924090282061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082F02AtanReduced - ((q11EdgeS001G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082F02AtanReduced * ((q11EdgeS001G030082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24789517930000000000) (982656784924090282061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082F02AtanRatio = N3.frac (24789517930000000000) (982656784924090282061) := rfl
  have hInt35 : (982656784924090282061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (982656784924090282061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24789517930000000000 : Int) * 982656784924090282061 = (24789517930000000000 : Int) * 982656784924090282061 := rfl
  have hBridge38 : ((q11EdgeS001G030082F02AtanReduced - ((q11EdgeS001G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082F02AtanReduced * ((q11EdgeS001G030082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082F02AtanDown_exact : rdn q11EdgeS001G030082F02AtanRatio = q11EdgeS001G030082F02AtanDown := by
  have hBridge1 : q11EdgeS001G030082F02AtanRatio = N3.frac (24789517930000000000) (982656784924090282061) := rfl
  have hInt2 : 0 < (982656784924090282061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27737419238 : Int) * 982656784924090282061 ≤ (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 491947864392372310482 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 < ((27737419238 : Int)+1) * 982656784924090282061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490708920531717971578 rfl
  have hBridge5 : (rdn q11EdgeS001G030082F02AtanRatio) = N3.frac (27737419238) 1099511627776 := root129_rdn_cert (27737419238 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27737419238 : Int) * 549755813888 = (13868709619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082F02AtanRatio) = q11EdgeS001G030082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082F02AtanUp_exact : rup q11EdgeS001G030082F02AtanRatio = q11EdgeS001G030082F02AtanUp := by
  have hBridge1 : q11EdgeS001G030082F02AtanRatio = N3.frac (24789517930000000000) (982656784924090282061) := rfl
  have hInt2 : 0 < (982656784924090282061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27737419239 : Int)-1) * 982656784924090282061 < (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491947864392372310481 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 ≤ (27737419239 : Int) * 982656784924090282061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 490708920531717971579 rfl
  have hBridge5 : (rup q11EdgeS001G030082F02AtanRatio) = N3.frac (27737419239) 1099511627776 := root129_rup_cert (27737419239 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082F02AtanUp = N3.frac (27737419239) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27737419239 : Int) * 1099511627776 = (27737419239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082F02AtanRatio) = q11EdgeS001G030082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082F02AtanH0 : Rat := ((8735936015563975163216863996224794786964044918410197195578019576677480935689348525663563243268245561545448552821793233837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G030082F02AtanH1 : Rat := ((9633294630660249996084969487374558790738785066670000635246616463738192384121355326372215153676443 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G030082F02AtanH2 : Rat := ((19122948432852519434544348796314200379667004420017704740789423382111514717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G030082F02AtanH3 : Rat := ((9038567583677374076315699445720760645134464876719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G030082F02AtanH4 : Rat := ((3322814933981764942315535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G030082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082F02AtanP1 : Rat := ((192341106496143125161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G030082F02AtanP2 : Rat := ((36995101248160671101684336776523711275921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G030082F02AtanP3 : Rat := ((7115678709008069094310250961913773121263395278679499708548281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G030082F02AtanP4 : Rat := ((1368637516361659244852905299969365754738979347009135547666553520641918801794398241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G030082F02AtanP5 : Rat := ((263245254289134729730395500770057314662201312034143582390648212404801637184678059420271823873141241801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G030082F02AtanP6 : Rat := ((50632883489830740846168796730556198310107634900890392392153916134350758249788115677924239530839708754751434823104508054961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G030082F02AtanH6_exact : hsum (-q11EdgeS001G030082F02AtanDown ^ 2) 6 0 = q11EdgeS001G030082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge8 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (-192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082F02AtanH5_exact : hsum (-q11EdgeS001G030082F02AtanDown ^ 2) 5 1 = q11EdgeS001G030082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge8 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (-192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-192341106496143125161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH6)) = q11EdgeS001G030082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F02AtanDown ^ 2) 5 0 q11EdgeS001G030082F02AtanH6 q11EdgeS001G030082F02AtanH5 q11EdgeS001G030082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_23f3375508aea323 : q11EdgeS001G030082F02AtanH4 = N3.frac (3322814933981764942315535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanH4_exact : hsum (-q11EdgeS001G030082F02AtanDown ^ 2) 4 2 = q11EdgeS001G030082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge8 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (-192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F02AtanH4 = N3.frac (3322814933981764942315535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_23f3375508aea323
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-192341106496143125161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-192341106496143125161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH5) = N3.frac (-192341106496143125161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-192341106496143125161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322814933981764942315535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH5)) = N3.frac (3322814933981764942315535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322814933981764942315535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322814933981764942315535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH5)) = q11EdgeS001G030082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F02AtanDown ^ 2) 4 1 q11EdgeS001G030082F02AtanH5 q11EdgeS001G030082F02AtanH4 q11EdgeS001G030082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1025aba939fb4c2c : q11EdgeS001G030082F02AtanH3 = N3.frac (9038567583677374076315699445720760645134464876719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanH3_exact : hsum (-q11EdgeS001G030082F02AtanDown ^ 2) 3 3 = q11EdgeS001G030082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge8 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (-192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F02AtanH3 = N3.frac (9038567583677374076315699445720760645134464876719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1025aba939fb4c2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F02AtanH4 = N3.frac (3322814933981764942315535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_23f3375508aea323
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-192341106496143125161 : Int) * (3322814933981764942315535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-639113901083961438514350958748648426659676135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH4) = N3.frac (-639113901083961438514350958748648426659676135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-639113901083961438514350958748648426659676135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038567583677374076315699445720760645134464876719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH4)) = N3.frac (9038567583677374076315699445720760645134464876719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038567583677374076315699445720760645134464876719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038567583677374076315699445720760645134464876719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH4)) = q11EdgeS001G030082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F02AtanDown ^ 2) 3 2 q11EdgeS001G030082F02AtanH4 q11EdgeS001G030082F02AtanH3 q11EdgeS001G030082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1f306bac5eb5389c : q11EdgeS001G030082F02AtanH2 = N3.frac (19122948432852519434544348796314200379667004420017704740789423382111514717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanH2_exact : hsum (-q11EdgeS001G030082F02AtanDown ^ 2) 2 4 = q11EdgeS001G030082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge8 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (-192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F02AtanH2 = N3.frac (19122948432852519434544348796314200379667004420017704740789423382111514717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1f306bac5eb5389c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F02AtanH3 = N3.frac (9038567583677374076315699445720760645134464876719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1025aba939fb4c2c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-192341106496143125161 : Int) * (9038567583677374076315699445720760645134464876719 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1738488090184676844958890783542834905493930167721358024218753252026759 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH3) = N3.frac (-1738488090184676844958890783542834905493930167721358024218753252026759) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1738488090184676844958890783542834905493930167721358024218753252026759 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19122948432852519434544348796314200379667004420017704740789423382111514717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH3)) = N3.frac (19122948432852519434544348796314200379667004420017704740789423382111514717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19122948432852519434544348796314200379667004420017704740789423382111514717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19122948432852519434544348796314200379667004420017704740789423382111514717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH3)) = q11EdgeS001G030082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F02AtanDown ^ 2) 2 3 q11EdgeS001G030082F02AtanH3 q11EdgeS001G030082F02AtanH2 q11EdgeS001G030082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6c547f0c981c4ea4 : q11EdgeS001G030082F02AtanH1 = N3.frac (9633294630660249996084969487374558790738785066670000635246616463738192384121355326372215153676443) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanH1_exact : hsum (-q11EdgeS001G030082F02AtanDown ^ 2) 1 5 = q11EdgeS001G030082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge8 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (-192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F02AtanH1 = N3.frac (9633294630660249996084969487374558790738785066670000635246616463738192384121355326372215153676443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c547f0c981c4ea4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F02AtanH2 = N3.frac (19122948432852519434544348796314200379667004420017704740789423382111514717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1f306bac5eb5389c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-192341106496143125161 : Int) * (19122948432852519434544348796314200379667004420017704740789423382111514717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3678129061043539720694851007600163816385727556303854162887665303463019303019030176695824494437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH2) = N3.frac (-3678129061043539720694851007600163816385727556303854162887665303463019303019030176695824494437) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3678129061043539720694851007600163816385727556303854162887665303463019303019030176695824494437 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633294630660249996084969487374558790738785066670000635246616463738192384121355326372215153676443 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH2)) = N3.frac (9633294630660249996084969487374558790738785066670000635246616463738192384121355326372215153676443) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633294630660249996084969487374558790738785066670000635246616463738192384121355326372215153676443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633294630660249996084969487374558790738785066670000635246616463738192384121355326372215153676443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH2)) = q11EdgeS001G030082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F02AtanDown ^ 2) 1 4 q11EdgeS001G030082F02AtanH2 q11EdgeS001G030082F02AtanH1 q11EdgeS001G030082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_50f3e653ae6f3883 : q11EdgeS001G030082F02AtanH0 = N3.frac (8735936015563975163216863996224794786964044918410197195578019576677480935689348525663563243268245561545448552821793233837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanH0_exact : hsum (-q11EdgeS001G030082F02AtanDown ^ 2) 0 6 = q11EdgeS001G030082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge8 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (-192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F02AtanH0 = N3.frac (8735936015563975163216863996224794786964044918410197195578019576677480935689348525663563243268245561545448552821793233837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_50f3e653ae6f3883
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F02AtanH1 = N3.frac (9633294630660249996084969487374558790738785066670000635246616463738192384121355326372215153676443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c547f0c981c4ea4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-192341106496143125161 : Int) * (9633294630660249996084969487374558790738785066670000635246616463738192384121355326372215153676443 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1852878548464546898135936383053010450438062208220257506193968648050324357872899523664441415033330959829270308646282323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH1) = N3.frac (-1852878548464546898135936383053010450438062208220257506193968648050324357872899523664441415033330959829270308646282323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1852878548464546898135936383053010450438062208220257506193968648050324357872899523664441415033330959829270308646282323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735936015563975163216863996224794786964044918410197195578019576677480935689348525663563243268245561545448552821793233837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH1)) = N3.frac (8735936015563975163216863996224794786964044918410197195578019576677480935689348525663563243268245561545448552821793233837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735936015563975163216863996224794786964044918410197195578019576677480935689348525663563243268245561545448552821793233837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735936015563975163216863996224794786964044918410197195578019576677480935689348525663563243268245561545448552821793233837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082F02AtanDown ^ 2)) * q11EdgeS001G030082F02AtanH1)) = q11EdgeS001G030082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F02AtanDown ^ 2) 0 5 q11EdgeS001G030082F02AtanH1 q11EdgeS001G030082F02AtanH0 q11EdgeS001G030082F02AtanH1_exact hBridge33
theorem q11EdgeS001G030082F02AtanP0_exact : (q11EdgeS001G030082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G030082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_73092d9c3880ee54 : q11EdgeS001G030082F02AtanP1 = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanP1_exact : (q11EdgeS001G030082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G030082F02AtanP1 = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73092d9c3880ee54
  have hBridge2 : q11EdgeS001G030082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge10 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (192341106496143125161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F02AtanP0 * (q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192341106496143125161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (192341106496143125161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F02AtanP0 * (q11EdgeS001G030082F02AtanDown ^ 2)) = q11EdgeS001G030082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02AtanDown ^ 2) 0 q11EdgeS001G030082F02AtanP0 q11EdgeS001G030082F02AtanP1 q11EdgeS001G030082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_beff7bb44e9c5993 : q11EdgeS001G030082F02AtanP2 = N3.frac (36995101248160671101684336776523711275921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanP2_exact : (q11EdgeS001G030082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G030082F02AtanP2 = N3.frac (36995101248160671101684336776523711275921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_beff7bb44e9c5993
  have hBridge2 : q11EdgeS001G030082F02AtanP1 = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73092d9c3880ee54
  have hBridge3 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge10 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192341106496143125161 : Int) * (192341106496143125161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (36995101248160671101684336776523711275921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F02AtanP1 * (q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (36995101248160671101684336776523711275921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36995101248160671101684336776523711275921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (36995101248160671101684336776523711275921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F02AtanP1 * (q11EdgeS001G030082F02AtanDown ^ 2)) = q11EdgeS001G030082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02AtanDown ^ 2) 1 q11EdgeS001G030082F02AtanP1 q11EdgeS001G030082F02AtanP2 q11EdgeS001G030082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e018308f8a9008f5 : q11EdgeS001G030082F02AtanP3 = N3.frac (7115678709008069094310250961913773121263395278679499708548281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanP3_exact : (q11EdgeS001G030082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G030082F02AtanP3 = N3.frac (7115678709008069094310250961913773121263395278679499708548281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e018308f8a9008f5
  have hBridge2 : q11EdgeS001G030082F02AtanP2 = N3.frac (36995101248160671101684336776523711275921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_beff7bb44e9c5993
  have hBridge3 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge10 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36995101248160671101684336776523711275921 : Int) * (192341106496143125161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7115678709008069094310250961913773121263395278679499708548281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F02AtanP2 * (q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (7115678709008069094310250961913773121263395278679499708548281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7115678709008069094310250961913773121263395278679499708548281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7115678709008069094310250961913773121263395278679499708548281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F02AtanP2 * (q11EdgeS001G030082F02AtanDown ^ 2)) = q11EdgeS001G030082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02AtanDown ^ 2) 2 q11EdgeS001G030082F02AtanP2 q11EdgeS001G030082F02AtanP3 q11EdgeS001G030082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8282cd3c01a211bc : q11EdgeS001G030082F02AtanP4 = N3.frac (1368637516361659244852905299969365754738979347009135547666553520641918801794398241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanP4_exact : (q11EdgeS001G030082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G030082F02AtanP4 = N3.frac (1368637516361659244852905299969365754738979347009135547666553520641918801794398241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8282cd3c01a211bc
  have hBridge2 : q11EdgeS001G030082F02AtanP3 = N3.frac (7115678709008069094310250961913773121263395278679499708548281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e018308f8a9008f5
  have hBridge3 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge10 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7115678709008069094310250961913773121263395278679499708548281 : Int) * (192341106496143125161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1368637516361659244852905299969365754738979347009135547666553520641918801794398241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F02AtanP3 * (q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (1368637516361659244852905299969365754738979347009135547666553520641918801794398241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1368637516361659244852905299969365754738979347009135547666553520641918801794398241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1368637516361659244852905299969365754738979347009135547666553520641918801794398241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F02AtanP3 * (q11EdgeS001G030082F02AtanDown ^ 2)) = q11EdgeS001G030082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02AtanDown ^ 2) 3 q11EdgeS001G030082F02AtanP3 q11EdgeS001G030082F02AtanP4 q11EdgeS001G030082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_297330f8d3d5cbb0 : q11EdgeS001G030082F02AtanP5 = N3.frac (263245254289134729730395500770057314662201312034143582390648212404801637184678059420271823873141241801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanP5_exact : (q11EdgeS001G030082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G030082F02AtanP5 = N3.frac (263245254289134729730395500770057314662201312034143582390648212404801637184678059420271823873141241801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_297330f8d3d5cbb0
  have hBridge2 : q11EdgeS001G030082F02AtanP4 = N3.frac (1368637516361659244852905299969365754738979347009135547666553520641918801794398241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8282cd3c01a211bc
  have hBridge3 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge10 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1368637516361659244852905299969365754738979347009135547666553520641918801794398241 : Int) * (192341106496143125161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (263245254289134729730395500770057314662201312034143582390648212404801637184678059420271823873141241801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F02AtanP4 * (q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (263245254289134729730395500770057314662201312034143582390648212404801637184678059420271823873141241801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (263245254289134729730395500770057314662201312034143582390648212404801637184678059420271823873141241801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (263245254289134729730395500770057314662201312034143582390648212404801637184678059420271823873141241801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F02AtanP4 * (q11EdgeS001G030082F02AtanDown ^ 2)) = q11EdgeS001G030082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02AtanDown ^ 2) 4 q11EdgeS001G030082F02AtanP4 q11EdgeS001G030082F02AtanP5 q11EdgeS001G030082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1f7c5ee7427af4fd : q11EdgeS001G030082F02AtanP6 = N3.frac (50632883489830740846168796730556198310107634900890392392153916134350758249788115677924239530839708754751434823104508054961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanP6_exact : (q11EdgeS001G030082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G030082F02AtanP6 = N3.frac (50632883489830740846168796730556198310107634900890392392153916134350758249788115677924239530839708754751434823104508054961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1f7c5ee7427af4fd
  have hBridge2 : q11EdgeS001G030082F02AtanP5 = N3.frac (263245254289134729730395500770057314662201312034143582390648212404801637184678059420271823873141241801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_297330f8d3d5cbb0
  have hBridge3 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13868709619 : Int) * (13868709619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (192341106496143125161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F02AtanDown ^ 2) = (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanDown) := pow_two q11EdgeS001G030082F02AtanDown
  have hBridge10 : (q11EdgeS001G030082F02AtanDown ^ 2) = N3.frac (192341106496143125161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (263245254289134729730395500770057314662201312034143582390648212404801637184678059420271823873141241801 : Int) * (192341106496143125161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (50632883489830740846168796730556198310107634900890392392153916134350758249788115677924239530839708754751434823104508054961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F02AtanP5 * (q11EdgeS001G030082F02AtanDown ^ 2)) = N3.frac (50632883489830740846168796730556198310107634900890392392153916134350758249788115677924239530839708754751434823104508054961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50632883489830740846168796730556198310107634900890392392153916134350758249788115677924239530839708754751434823104508054961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (50632883489830740846168796730556198310107634900890392392153916134350758249788115677924239530839708754751434823104508054961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F02AtanP5 * (q11EdgeS001G030082F02AtanDown ^ 2)) = q11EdgeS001G030082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F02AtanDown ^ 2) 5 q11EdgeS001G030082F02AtanP5 q11EdgeS001G030082F02AtanP6 q11EdgeS001G030082F02AtanP5_exact hBridge19
def q11EdgeS001G030082F02AtanSeries : QI := ⟨((476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981 : Rat) / (45045 * 2 ^ 507)), ((476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G030082F02AtanShifted : QI := ⟨((476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981 : Rat) / (45045 * 2 ^ 507)), ((476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G030082F02AtanPositive : QI := ⟨((556383777244684546726218045992725189853714400278920269834189022139898059038990233350820338861207590253630940954495182079197351105705652629265004154002622163632596917288721 : Rat) / (859165191650390625 * 2 ^ 507)), ((556383777245011951231469745371652166221689643059271020071827404593900831381050290230705555399758566774574690310751668968020507025152052843666108506722106978262262243524847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G030082F02AtanValue : QI := ⟨((424844322189 : Rat) / 274877906944), ((849688644379 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f562ebfb90d9344d : q11EdgeS001G030082F02AtanSeries.lo = N3.frac (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f518a666c3792ec2 : q11EdgeS001G030082F02AtanSeries.hi = N3.frac (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanSeries_exact : atser q11EdgeS001G030082F02AtanRatio = q11EdgeS001G030082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082F02AtanRatio q11EdgeS001G030082F02AtanDown q11EdgeS001G030082F02AtanUp q11EdgeS001G030082F02AtanH0 q11EdgeS001G030082F02AtanP6 q11EdgeS001G030082F02AtanSeries
    q11EdgeS001G030082F02AtanDown_exact q11EdgeS001G030082F02AtanUp_exact q11EdgeS001G030082F02AtanH0_exact q11EdgeS001G030082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F02AtanDown = N3.frac (13868709619) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G030082F02AtanUp = N3.frac (27737419239) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082F02AtanH0 = N3.frac (8735936015563975163216863996224794786964044918410197195578019576677480935689348525663563243268245561545448552821793233837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_50f3e653ae6f3883
  have hBridge7 : q11EdgeS001G030082F02AtanP6 = N3.frac (50632883489830740846168796730556198310107634900890392392153916134350758249788115677924239530839708754751434823104508054961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1f7c5ee7427af4fd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (13868709619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13868709619 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13868709619 : Int) * (8735936015563975163216863996224794786964044918410197195578019576677480935689348525663563243268245561545448552821793233837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (121156159850020636055982816687457591148269305567103572033999704368037287913483988293713727909729154216659418850189233414944318178103 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanH0) = N3.frac (121156159850020636055982816687457591148269305567103572033999704368037287913483988293713727909729154216659418850189233414944318178103) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13868709619 : Int) * (50632883489830740846168796730556198310107634900890392392153916134350758249788115677924239530839708754751434823104508054961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (702212758293121884255157390514720498723461301075318696633749436820989657258780044614312606734616715954179736085241054304100601369859 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanP6) = N3.frac (702212758293121884255157390514720498723461301075318696633749436820989657258780044614312606734616715954179736085241054304100601369859) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (702212758293121884255157390514720498723461301075318696633749436820989657258780044614312606734616715954179736085241054304100601369859 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (702212758293121884255157390514720498723461301075318696633749436820989657258780044614312606734616715954179736085241054304100601369859 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanP6) / (13 : Rat)) = N3.frac (702212758293121884255157390514720498723461301075318696633749436820989657258780044614312606734616715954179736085241054304100601369859) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((121156159850020636055982816687457591148269305567103572033999704368037287913483988293713727909729154216659418850189233414944318178103 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (702212758293121884255157390514720498723461301075318696633749436820989657258780044614312606734616715954179736085241054304100601369859 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanH0) - ((q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanP6) / (13 : Rat))) = N3.frac (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((121156159850020636055982816687457591148269305567103572033999704368037287913483988293713727909729154216659418850189233414944318178103 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (702212758293121884255157390514720498723461301075318696633749436820989657258780044614312606734616715954179736085241054304100601369859 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (476023632006153481740153115098320561866076527655128040450113465201660313816336452681139470427588291709120817115230778461773784678612458272529098068398269851 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanH0) + ((q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanP6) / (13 : Rat))) = N3.frac (476023632006153481740153115098320561866076527655128040450113465201660313816336452681139470427588291709120817115230778461773784678612458272529098068398269851) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27737419239 : Int) * 549755813888 - (13868709619 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G030082F02AtanUp - q11EdgeS001G030082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((476023632006153481740153115098320561866076527655128040450113465201660313816336452681139470427588291709120817115230778461773784678612458272529098068398269851 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanH0) + ((q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G030082F02AtanUp - q11EdgeS001G030082F02AtanDown)) = N3.frac (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082F02AtanSeries.lo = N3.frac (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f562ebfb90d9344d
  have hBridge52 : q11EdgeS001G030082F02AtanSeries.hi = N3.frac (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f518a666c3792ec2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanH0) - ((q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanP6) / (13 : Rat))) = q11EdgeS001G030082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanH0) + ((q11EdgeS001G030082F02AtanDown * q11EdgeS001G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G030082F02AtanUp - q11EdgeS001G030082F02AtanDown)) = q11EdgeS001G030082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1478614cbbbc3240 : q11EdgeS001G030082F02AtanShifted.lo = N3.frac (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e017fb9c97c84c4 : q11EdgeS001G030082F02AtanShifted.hi = N3.frac (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanShifted_exact : atanS q11EdgeS001G030082F02AtanReduced = q11EdgeS001G030082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082F02AtanReduced q11EdgeS001G030082F02AtanRatio q11EdgeS001G030082F02AtanIndex q11EdgeS001G030082F02AtanSeries q11EdgeS001G030082F02AtanShifted
    q11EdgeS001G030082F02AtanIndex_exact q11EdgeS001G030082F02AtanRatio_exact q11EdgeS001G030082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F02AtanSeries.lo = N3.frac (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f562ebfb90d9344d
  have hBridge5 : q11EdgeS001G030082F02AtanSeries.hi = N3.frac (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f518a666c3792ec2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082F02AtanSeries.lo) = N3.frac (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082F02AtanSeries.hi) = N3.frac (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082F02AtanShifted.lo = N3.frac (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1478614cbbbc3240
  have hBridge17 : q11EdgeS001G030082F02AtanShifted.hi = N3.frac (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e017fb9c97c84c4
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082F02AtanSeries.lo) = q11EdgeS001G030082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082F02AtanSeries.hi) = q11EdgeS001G030082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2bb45b212ba71c7b : q11EdgeS001G030082F02AtanPositive.lo = N3.frac (556383777244684546726218045992725189853714400278920269834189022139898059038990233350820338861207590253630940954495182079197351105705652629265004154002622163632596917288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_667d5aebbbc6146e : q11EdgeS001G030082F02AtanPositive.hi = N3.frac (556383777245011951231469745371652166221689643059271020071827404593900831381050290230705555399758566774574690310751668968020507025152052843666108506722106978262262243524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F02AtanPositive_exact : atanP q11EdgeS001G030082F02AtanMagnitude = q11EdgeS001G030082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082F02AtanMagnitude q11EdgeS001G030082F02AtanReduced q11EdgeS001G030082F02AtanShifted q11EdgeS001G030082F02AtanPositive
    q11EdgeS001G030082F02AtanReduced_exact q11EdgeS001G030082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F02AtanMagnitude = N3.frac (982656784924090282061) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (1 : Int) * 24789517930000000000 < (982656784924090282061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957867266994090282060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082F02AtanShifted.lo = N3.frac (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1478614cbbbc3240
  have hBridge24 : q11EdgeS001G030082F02AtanShifted.hi = N3.frac (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e017fb9c97c84c4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (476023632023318906965859153924319591067252452489410951013631974172662599613006969035526230969375302013380460162214958651271314137636561551883778343254451611 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556383777244684546726218045992725189853714400278920269834189022139898059038990233350820338861207590253630940954495182079197351105705652629265004154002622163632596917288721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082F02AtanShifted.hi) = N3.frac (556383777244684546726218045992725189853714400278920269834189022139898059038990233350820338861207590253630940954495182079197351105705652629265004154002622163632596917288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (476023632006153481735286780683349227208188286938861027393959878385208355248664569083970012102784945999943630750559884620211319107541737766201680900905146981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556383777245011951231469745371652166221689643059271020071827404593900831381050290230705555399758566774574690310751668968020507025152052843666108506722106978262262243524847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082F02AtanShifted.lo) = N3.frac (556383777245011951231469745371652166221689643059271020071827404593900831381050290230705555399758566774574690310751668968020507025152052843666108506722106978262262243524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082F02AtanPositive.lo = N3.frac (556383777244684546726218045992725189853714400278920269834189022139898059038990233350820338861207590253630940954495182079197351105705652629265004154002622163632596917288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bb45b212ba71c7b
  have hBridge46 : q11EdgeS001G030082F02AtanPositive.hi = N3.frac (556383777245011951231469745371652166221689643059271020071827404593900831381050290230705555399758566774574690310751668968020507025152052843666108506722106978262262243524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_667d5aebbbc6146e
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (556383777244684546726218045992725189853714400278920269834189022139898059038990233350820338861207590253630940954495182079197351105705652629265004154002622163632596917288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556383777244684546726218045992725189853714400278920269834189022139898059038990233350820338861207590253630940954495182079197351105705652629265004154002622163632596917288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082F02AtanShifted.hi) = q11EdgeS001G030082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (556383777245011951231469745371652166221689643059271020071827404593900831381050290230705555399758566774574690310751668968020507025152052843666108506722106978262262243524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556383777245011951231469745371652166221689643059271020071827404593900831381050290230705555399758566774574690310751668968020507025152052843666108506722106978262262243524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082F02AtanShifted.lo) = q11EdgeS001G030082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082F02AtanValue_exact : atanI q11EdgeS001G030082F02AtanArgument = q11EdgeS001G030082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082F02AtanArgument q11EdgeS001G030082F02AtanMagnitude q11EdgeS001G030082F02AtanPositive q11EdgeS001G030082F02AtanValue
    q11EdgeS001G030082F02AtanMagnitude_exact q11EdgeS001G030082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F02AtanArgument = N3.frac (982656784924090282061) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (0 : Int) * 24789517930000000000 ≤ (982656784924090282061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982656784924090282061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082F02AtanPositive.lo = N3.frac (556383777244684546726218045992725189853714400278920269834189022139898059038990233350820338861207590253630940954495182079197351105705652629265004154002622163632596917288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bb45b212ba71c7b
  have hBridge10 : q11EdgeS001G030082F02AtanPositive.hi = N3.frac (556383777245011951231469745371652166221689643059271020071827404593900831381050290230705555399758566774574690310751668968020507025152052843666108506722106978262262243524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_667d5aebbbc6146e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1699377288756 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (556383777244684546726218045992725189853714400278920269834189022139898059038990233350820338861207590253630940954495182079197351105705652629265004154002622163632596917288721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40675257443233620525838278336297491694913199636774501874616942368249605619516294083508569893618828199520300584446001192590078847284939938487574623120465742201263275114496 rfl
  have hInt13 : (556383777244684546726218045992725189853714400278920269834189022139898059038990233350820338861207590253630940954495182079197351105705652629265004154002622163632596917288721 : Int) * 1099511627776 < ((1699377288756 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 319309800986165086834376882536747439485747544904265179380936914262342061516832742353788552442368361153169373943205227807923083557767324539264338280354734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G030082F02AtanPositive.lo) = N3.frac (1699377288756) 1099511627776 := root129_rdn_cert (1699377288756 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1699377288758 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (556383777245011951231469745371652166221689643059271020071827404593900831381050290230705555399758566774574690310751668968020507025152052843666108506722106978262262243524847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40675259524326837879831136053596107206497877104331534675288750372862947636909405986631898454850849276952654945944878184038348961946319291375262565222207210190240871350271 rfl
  have hInt17 : (556383777245011951231469745371652166221689643059271020071827404593900831381050290230705555399758566774574690310751668968020507025152052843666108506722106978262262243524847 : Int) * 1099511627776 ≤ (1699377288758 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 319309798905071869480384024819448823974162867436708146580265106257728719499439630450665223881136340075737019581706350816474813443105945186376650338252992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G030082F02AtanPositive.hi) = N3.frac (1699377288758) 1099511627776 := root129_rup_cert (1699377288758 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082F02AtanValue.lo = N3.frac (424844322189) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G030082F02AtanValue.hi = N3.frac (849688644379) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699377288756 : Int) * 274877906944 = (424844322189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082F02AtanPositive.lo) = q11EdgeS001G030082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699377288758 : Int) * 549755813888 = (849688644379 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082F02AtanPositive.hi) = q11EdgeS001G030082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082F02 : EV := ⟨⟨((3384433707969 : Rat) / 1099511627776), ((423054213511 : Rat) / 137438953472)⟩, ⟨((3494985387487 : Rat) / 2199023255552), ((3494985387535 : Rat) / 2199023255552)⟩, ⟨((424844322189 : Rat) / 274877906944), ((849688644379 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G030082F02AtU_exact : edge q11EdgeS001G030082F02U q11EdgeS001G030082Y = q11EdgeS001G030082F02 := by
  refine q11Edge082_exact q11EdgeS001G030082F02U q11EdgeS001G030082Y q11EdgeS001G030082F02LogArgument q11EdgeS001G030082F02AtanArgument q11EdgeS001G030082F02LogValue q11EdgeS001G030082F02AtanValue q11EdgeS001G030082F02
    q11EdgeS001G030082F02LogArgument_exact q11EdgeS001G030082F02AtanArgument_exact q11EdgeS001G030082F02LogValue_exact q11EdgeS001G030082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F02U = N3.frac (982656784924090282061) (200585915790318445000) := rfl
  have hBridge5 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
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
  have hInt17 : 0 < (200585915790318445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200585915790318444999 rfl
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (982656784924090282061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982656784924090282061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082F02LogValue.lo = N3.frac (3494985387487) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G030082F02LogValue.hi = N3.frac (3494985387535) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3494985387487 : Int) * (2199023255552 : Int) = (3494985387487 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.lo) = N3.frac (3494985387487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3494985387535 : Int) * (2199023255552 : Int) = (3494985387535 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.hi) = N3.frac (3494985387535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082F02AtanValue.lo = N3.frac (424844322189) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G030082F02AtanValue.hi = N3.frac (849688644379) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3494985387487 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1295962131935 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.lo) - (1 : Rat)) = N3.frac (1295962131935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88218618711821077985338851328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (982656784924090282061 : Int) * (1295962131935 : Int) * (88218618711821077985338851328000 : Int) = (254697196390123361816037809143607 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.lo) - (1 : Rat))) = N3.frac (254697196390123361816037809143607) (88218618711821077985338851328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86150994835762771470057472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (424844322189 : Int) * (86150994835762771470057472 : Int) = (16455759284942050544953125 : Int) * 40117183158063689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082F02AtanValue.lo) = N3.frac (16455759284942050544953125) (86150994835762771470057472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88218618711821077985338851328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86150994835762771470057472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88218618711821077985338851328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((254697196390123361816037809143607 : Int) * 86150994835762771470057472 + (16455759284942050544953125 : Int) * 88218618711821077985338851328000) * (88218618711821077985338851328000 : Int) = (271547893897904021574069809143607 : Int) * 88218618711821077985338851328000 * 86150994835762771470057472 := rfl
  have hBridge57 : ((q11EdgeS001G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F02AtanValue.lo)) = N3.frac (271547893897904021574069809143607) (88218618711821077985338851328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3494985387535 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1295962131983 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.hi) - (1 : Rat)) = N3.frac (1295962131983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (982656784924090282061 : Int) * (1295962131983 : Int) * (441093093559105389926694256640000 : Int) = (1273485981997784334756545379256963 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.hi) - (1 : Rat))) = N3.frac (1273485981997784334756545379256963) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (849688644379 : Int) * (172301989671525542940114944 : Int) = (32911518569922834711671875 : Int) * 40117183158063689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082F02AtanValue.hi) = N3.frac (32911518569922834711671875) (172301989671525542940114944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1273485981997784334756545379256963 : Int) * 172301989671525542940114944 + (32911518569922834711671875 : Int) * 441093093559105389926694256640000) * (441093093559105389926694256640000 : Int) = (1357739469536786791618425379256963 : Int) * 441093093559105389926694256640000 * 172301989671525542940114944 := rfl
  have hBridge77 : ((q11EdgeS001G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F02AtanValue.hi)) = N3.frac (1357739469536786791618425379256963) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88218618711821077985338851328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3384433707969 : Int) * 88218618711821077985338851328000 ≤ (271547893897904021574069809143607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76971097111032785606721281196032 rfl
  have hInt80 : (271547893897904021574069809143607 : Int) * 1099511627776 < ((3384433707969 : Int)+1) * 88218618711821077985338851328000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11247521600788292378617570131967 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F02AtanValue.lo))) = N3.frac (3384433707969) 1099511627776 := root129_rdn_cert (3384433707969 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441093093559105389926694256640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3384433708088 : Int)-1) * 441093093559105389926694256640000 < (1357739469536786791618425379256963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306138833001542114772312064524287 rfl
  have hInt84 : (1357739469536786791618425379256963 : Int) * 1099511627776 ≤ (3384433708088 : Int) * 441093093559105389926694256640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134954260557563275154382192115712 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F02AtanValue.hi))) = N3.frac (3384433708088) 1099511627776 := root129_rup_cert (3384433708088 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082F02.g.lo = N3.frac (3384433707969) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3384433707969 : Int) * 1099511627776 = (3384433707969 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F02AtanValue.lo))) = q11EdgeS001G030082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082F02.g.hi = N3.frac (423054213511) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3384433708088 : Int) * 137438953472 = (423054213511 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F02AtanValue.hi))) = q11EdgeS001G030082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082F02.l.lo = N3.frac (3494985387487) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3494985387487 : Int) * 2199023255552 = (3494985387487 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.lo) = q11EdgeS001G030082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082F02.l.hi = N3.frac (3494985387535) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3494985387535 : Int) * 2199023255552 = (3494985387535 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F02LogValue.hi) = q11EdgeS001G030082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082F02.a.lo = N3.frac (424844322189) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424844322189 : Int) * 274877906944 = (424844322189 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G030082F02AtanValue.lo = q11EdgeS001G030082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082F02.a.hi = N3.frac (849688644379) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849688644379 : Int) * 549755813888 = (849688644379 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G030082F02AtanValue.hi = q11EdgeS001G030082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082F02_exact : edge (q11EdgeS001G030082X + frequencyEdge 2) q11EdgeS001G030082Y = q11EdgeS001G030082F02 := by
  rw [q11EdgeS001G030082F02U_exact]
  exact q11EdgeS001G030082F02AtU_exact

end Li2Lean.P0.Q11Data
end
