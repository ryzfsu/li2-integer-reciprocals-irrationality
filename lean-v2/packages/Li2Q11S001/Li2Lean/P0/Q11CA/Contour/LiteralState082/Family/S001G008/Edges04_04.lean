/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G008.Coordinates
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
def q11EdgeS001G008082P04U : Rat := ((2068941477335859269299 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082P04LogArgument : Rat := ((4291867771187205878638654078020058203951401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082P04AtanArgument : Rat := ((2068941477335859269299 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082P04U_exact : q11EdgeS001G008082X - pinnedEdge 4 = q11EdgeS001G008082P04U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 32 - (24 : Int) * 1251731307114131005000) * (1251731307114131005000 : Int) = (2068941477335859269299 : Int) * 1251731307114131005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G008082X - pinnedEdge 4) = N3.frac (2068941477335859269299) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082P04U = N3.frac (2068941477335859269299) (1251731307114131005000) := rfl
  have hInt9 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2068941477335859269299 : Int) * 1251731307114131005000 = (2068941477335859269299 : Int) * 1251731307114131005000 := rfl
  have hBridge12 : (q11EdgeS001G008082X - pinnedEdge 4) = q11EdgeS001G008082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082P04LogArgument_exact : q11EdgeS001G008082P04U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082P04LogArgument := by
  have hBridge1 : q11EdgeS001G008082P04U = N3.frac (2068941477335859269299) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2068941477335859269299 : Int) * (2068941477335859269299 : Int) * (1566831265209650953128772956302310025000000 : Int) = (4280518836640687874488029078020058203951401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082P04U * q11EdgeS001G008082P04U) = N3.frac (4280518836640687874488029078020058203951401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04U ^ 2) = (q11EdgeS001G008082P04U * q11EdgeS001G008082P04U) := pow_two q11EdgeS001G008082P04U
  have hBridge8 : (q11EdgeS001G008082P04U ^ 2) = N3.frac (4280518836640687874488029078020058203951401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt10 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21306275645000000 : Int) * (21306275645000000 : Int) * (62673250608386038125150918252092401 : Int) = (453957381860720166025000000000000 : Int) * 250346261422826201 * 250346261422826201 := rfl
  have hBridge14 : (q11EdgeS001G008082Y * q11EdgeS001G008082Y) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G008082Y ^ 2) = (q11EdgeS001G008082Y * q11EdgeS001G008082Y) := pow_two q11EdgeS001G008082Y
  have hBridge16 : (q11EdgeS001G008082Y ^ 2) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := hBridge15.trans hBridge14
  have hInt17 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4280518836640687874488029078020058203951401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (4291867771187205878638654078020058203951401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082P04U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (4291867771187205878638654078020058203951401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082P04LogArgument = N3.frac (4291867771187205878638654078020058203951401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4291867771187205878638654078020058203951401 : Int) * 1566831265209650953128772956302310025000000 = (4291867771187205878638654078020058203951401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082P04U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082P04AtanArgument_exact : q11EdgeS001G008082P04U / q11EdgeS001G008082Y = q11EdgeS001G008082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G008082P04U = N3.frac (2068941477335859269299) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2068941477335859269299 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (2068941477335859269299 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082P04U / q11EdgeS001G008082Y) = N3.frac (2068941477335859269299) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082P04AtanArgument = N3.frac (2068941477335859269299) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2068941477335859269299 : Int) * 106531378225000000000 = (2068941477335859269299 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082P04U / q11EdgeS001G008082Y) = q11EdgeS001G008082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082P04LogK : Int := 2
def q11EdgeS001G008082P04LogDown : Rat := ((376473094461 : Rat) / 549755813888)
def q11EdgeS001G008082P04LogUp : Rat := ((752946188923 : Rat) / 1099511627776)
def q11EdgeS001G008082P04LogY : Rat := ((-173282719427 : Rat) / 926228908349)
theorem q11EdgeS001G008082P04LogK_exact : logRed q11EdgeS001G008082P04LogArgument = q11EdgeS001G008082P04LogK := by
  have hBridge1 : q11EdgeS001G008082P04LogArgument = N3.frac (4291867771187205878638654078020058203951401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (517659594154863314963722437194386839008601 : Int) * 4291867771187205878638654078020058203951401 + (-1417974339631158107983438736498292685106945 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082P04LogArgument.num = (4291867771187205878638654078020058203951401 : Int) ∧ q11EdgeS001G008082P04LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (517659594154863314963722437194386839008601) (-1417974339631158107983438736498292685106945) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4291867771187205878638654078020058203951401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4291867771187205878638654078020058203951401 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4291867771187205878638654078020058203951401 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1566831265209650953128772956302310025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1566831265209650953128772956302310025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1566831265209650953128772956302310025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3133662530419301906257545912604620050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4291867771187205878638654078020058203951401 : Int) * 1 * (3133662530419301906257545912604620050000000 : Int) = (4291867771187205878638654078020058203951401 : Int) * 1566831265209650953128772956302310025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082P04LogArgument / pow2z (1 : Int)) = N3.frac (4291867771187205878638654078020058203951401) (3133662530419301906257545912604620050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3133662530419301906257545912604620050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3133662530419301906257545912604620049999999 rfl
  have hInt41 : (4 : Int) * 3133662530419301906257545912604620050000000 < (4291867771187205878638654078020058203951401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340953191884410010885778583641694411854202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G008082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G008082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4291867771187205878638654078020058203951401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G008082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G008082P04LogDown_exact : rdn (q11EdgeS001G008082P04LogArgument / pow2z q11EdgeS001G008082P04LogK) = q11EdgeS001G008082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P04LogArgument = N3.frac (4291867771187205878638654078020058203951401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6267325060838603812515091825209240100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4291867771187205878638654078020058203951401 : Int) * 1 * (6267325060838603812515091825209240100000000 : Int) = (4291867771187205878638654078020058203951401 : Int) * 1566831265209650953128772956302310025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P04LogArgument / pow2z q11EdgeS001G008082P04LogK) = N3.frac (4291867771187205878638654078020058203951401) (6267325060838603812515091825209240100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6267325060838603812515091825209240100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752946188922 : Int) * 6267325060838603812515091825209240100000000 ≤ (4291867771187205878638654078020058203951401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3629317678525054837440400490209736505714176 rfl
  have hInt18 : (4291867771187205878638654078020058203951401 : Int) * 1099511627776 < ((752946188922 : Int)+1) * 6267325060838603812515091825209240100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2638007382313548975074691334999503594285823 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082P04LogArgument / pow2z q11EdgeS001G008082P04LogK)) = N3.frac (752946188922) 1099511627776 := root129_rdn_cert (752946188922 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P04LogDown = N3.frac (376473094461) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752946188922 : Int) * 549755813888 = (376473094461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082P04LogArgument / pow2z q11EdgeS001G008082P04LogK)) = q11EdgeS001G008082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P04LogUp_exact : rup (q11EdgeS001G008082P04LogArgument / pow2z q11EdgeS001G008082P04LogK) = q11EdgeS001G008082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P04LogArgument = N3.frac (4291867771187205878638654078020058203951401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6267325060838603812515091825209240100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4291867771187205878638654078020058203951401 : Int) * 1 * (6267325060838603812515091825209240100000000 : Int) = (4291867771187205878638654078020058203951401 : Int) * 1566831265209650953128772956302310025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P04LogArgument / pow2z q11EdgeS001G008082P04LogK) = N3.frac (4291867771187205878638654078020058203951401) (6267325060838603812515091825209240100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6267325060838603812515091825209240100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752946188923 : Int)-1) * 6267325060838603812515091825209240100000000 < (4291867771187205878638654078020058203951401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3629317678525054837440400490209736505714175 rfl
  have hInt18 : (4291867771187205878638654078020058203951401 : Int) * 1099511627776 ≤ (752946188923 : Int) * 6267325060838603812515091825209240100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2638007382313548975074691334999503594285824 rfl
  have hBridge19 : (rup (q11EdgeS001G008082P04LogArgument / pow2z q11EdgeS001G008082P04LogK)) = N3.frac (752946188923) 1099511627776 := root129_rup_cert (752946188923 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P04LogUp = N3.frac (752946188923) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752946188923 : Int) * 1099511627776 = (752946188923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082P04LogArgument / pow2z q11EdgeS001G008082P04LogK)) = q11EdgeS001G008082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P04LogY_exact : logCoordinate q11EdgeS001G008082P04LogDown = q11EdgeS001G008082P04LogY := by
  have hBridge1 : q11EdgeS001G008082P04LogDown = N3.frac (376473094461) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376473094461 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173282719427 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082P04LogDown - (1 : Rat)) = N3.frac (-173282719427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376473094461 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926228908349 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082P04LogDown + (1 : Rat)) = N3.frac (926228908349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-173282719427 : Int) * 549755813888 * (926228908349 : Int) = (-173282719427 : Int) * 549755813888 * (926228908349 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082P04LogDown - (1 : Rat)) / (q11EdgeS001G008082P04LogDown + (1 : Rat))) = N3.frac (-173282719427) (926228908349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082P04LogDown = ((q11EdgeS001G008082P04LogDown - (1 : Rat)) / (q11EdgeS001G008082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082P04LogDown = N3.frac (-173282719427) (926228908349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt23 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-173282719427 : Int) * 926228908349 = (-173282719427 : Int) * 926228908349 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082P04LogDown = q11EdgeS001G008082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082P04LogH0 : Rat := ((1629415824144274018267868959326780330889000352734923202980806952210535389871079108606734789619593023354169539904146790006348 : Rat) / 1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465)
def q11EdgeS001G008082P04LogH1 : Rat := ((639122359921654885432159866757888785002028357971034570701057474470715324327203622217601219788217027 : Rat) / 1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465)
def q11EdgeS001G008082P04LogH2 : Rat := ((448811263528760332357898373380787653220040283475485479323518707462033641568 : Rat) / 2187828262341207620968024156747961246935911712379960628525958807583178594465)
def q11EdgeS001G008082P04LogH3 : Rat := ((74903574737474974026257286379396348245781750432415 : Rat) / 510042729025919840246352093052677603479354313959493)
def q11EdgeS001G008082P04LogH4 : Rat := ((9707142004943330289838772 : Rat) / 84932099075476643948674299)
def q11EdgeS001G008082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P04LogP1 : Rat := ((30026900852016403208329 : Rat) / 857899990661380241905801)
def q11EdgeS001G008082P04LogP2 : Rat := ((901614774776823400924299436257859484574972241 : Rat) / 735992393976796306271792342067355849176557451601)
def q11EdgeS001G008082P04LogP3 : Rat := ((27072697448936776062050552978800444223891829766448341163688514995289 : Rat) / 631407867919540438951810723448185064050768170961027598420190132058637401)
def q11EdgeS001G008082P04LogP4 : Rat := ((812909202095861986728001850883509632055796977177128898704765397929182499087760365920562081 : Rat) / 541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201)
def q11EdgeS001G008082P04LogP5 : Rat := ((24409144013024212793951991056148763570944356566744245657800706727199429622609063919953154700034017263679420772649 : Rat) / 464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001)
def q11EdgeS001G008082P04LogP6 : Rat := ((732930947161667822513724539942750110367654015543834551060344506327933543545443823895793470986541906380223731741683672460951811692193521 : Rat) / 398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801)
theorem q11EdgeS001G008082P04LogH6_exact : hsum (q11EdgeS001G008082P04LogY ^ 2) 6 0 = q11EdgeS001G008082P04LogH6 := by
  have hBridge1 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt2 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge6 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge8 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082P04LogH5_exact : hsum (q11EdgeS001G008082P04LogY ^ 2) 5 1 = q11EdgeS001G008082P04LogH5 := by
  have hBridge1 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt2 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge6 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge8 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30026900852016403208329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 857899990661380241905801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH6)) = q11EdgeS001G008082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 5 0 q11EdgeS001G008082P04LogH6 q11EdgeS001G008082P04LogH5 q11EdgeS001G008082P04LogH6_exact hBridge32
theorem q11EdgeS001G008082P04LogH4_exact : hsum (q11EdgeS001G008082P04LogY ^ 2) 4 2 = q11EdgeS001G008082P04LogH4 := by
  have hBridge1 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt2 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge6 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge8 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P04LogH4 = N3.frac (9707142004943330289838772) (84932099075476643948674299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9436899897275182660963811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30026900852016403208329 : Int) * (1 : Int) * (9436899897275182660963811 : Int) = (30026900852016403208329 : Int) * 857899990661380241905801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH5) = N3.frac (30026900852016403208329) (9436899897275182660963811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9436899897275182660963811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84932099075476643948674299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9436899897275182660963811 + (30026900852016403208329 : Int) * 9) * (84932099075476643948674299 : Int) = (9707142004943330289838772 : Int) * 9 * 9436899897275182660963811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH5)) = N3.frac (9707142004943330289838772) (84932099075476643948674299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84932099075476643948674299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84932099075476643948674299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9707142004943330289838772 : Int) * 84932099075476643948674299 = (9707142004943330289838772 : Int) * 84932099075476643948674299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH5)) = q11EdgeS001G008082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 4 1 q11EdgeS001G008082P04LogH5 q11EdgeS001G008082P04LogH4 q11EdgeS001G008082P04LogH5_exact hBridge32
theorem q11EdgeS001G008082P04LogH3_exact : hsum (q11EdgeS001G008082P04LogY ^ 2) 3 3 = q11EdgeS001G008082P04LogH3 := by
  have hBridge1 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt2 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge6 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge8 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P04LogH3 = N3.frac (74903574737474974026257286379396348245781750432415) (510042729025919840246352093052677603479354313959493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P04LogH4 = N3.frac (9707142004943330289838772) (84932099075476643948674299) := rfl
  have hInt19 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84932099075476643948674299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72863247003702834320907441864668229068479187708499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30026900852016403208329 : Int) * (9707142004943330289838772 : Int) * (72863247003702834320907441864668229068479187708499 : Int) = (291475390538877100764263502104017025328937531988 : Int) * 857899990661380241905801 * 84932099075476643948674299 := rfl
  have hBridge23 : ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH4) = N3.frac (291475390538877100764263502104017025328937531988) (72863247003702834320907441864668229068479187708499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72863247003702834320907441864668229068479187708499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (510042729025919840246352093052677603479354313959493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72863247003702834320907441864668229068479187708499 + (291475390538877100764263502104017025328937531988 : Int) * 7) * (510042729025919840246352093052677603479354313959493 : Int) = (74903574737474974026257286379396348245781750432415 : Int) * 7 * 72863247003702834320907441864668229068479187708499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH4)) = N3.frac (74903574737474974026257286379396348245781750432415) (510042729025919840246352093052677603479354313959493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510042729025919840246352093052677603479354313959493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (510042729025919840246352093052677603479354313959493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74903574737474974026257286379396348245781750432415 : Int) * 510042729025919840246352093052677603479354313959493 = (74903574737474974026257286379396348245781750432415 : Int) * 510042729025919840246352093052677603479354313959493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH4)) = q11EdgeS001G008082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 3 2 q11EdgeS001G008082P04LogH4 q11EdgeS001G008082P04LogH3 q11EdgeS001G008082P04LogH4_exact hBridge32
theorem q11EdgeS001G008082P04LogH2_exact : hsum (q11EdgeS001G008082P04LogY ^ 2) 2 4 = q11EdgeS001G008082P04LogH2 := by
  have hBridge1 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt2 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge6 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge8 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P04LogH2 = N3.frac (448811263528760332357898373380787653220040283475485479323518707462033641568) (2187828262341207620968024156747961246935911712379960628525958807583178594465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P04LogH3 = N3.frac (74903574737474974026257286379396348245781750432415) (510042729025919840246352093052677603479354313959493) := rfl
  have hInt19 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (510042729025919840246352093052677603479354313959493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (437565652468241524193604831349592249387182342475992125705191761516635718893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30026900852016403208329 : Int) * (74903574737474974026257286379396348245781750432415 : Int) * (437565652468241524193604831349592249387182342475992125705191761516635718893 : Int) = (2249122212103761632858708406239080766571588199898670723665389189079584535 : Int) * 857899990661380241905801 * 510042729025919840246352093052677603479354313959493 := rfl
  have hBridge23 : ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH3) = N3.frac (2249122212103761632858708406239080766571588199898670723665389189079584535) (437565652468241524193604831349592249387182342475992125705191761516635718893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (437565652468241524193604831349592249387182342475992125705191761516635718893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2187828262341207620968024156747961246935911712379960628525958807583178594465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 437565652468241524193604831349592249387182342475992125705191761516635718893 + (2249122212103761632858708406239080766571588199898670723665389189079584535 : Int) * 5) * (2187828262341207620968024156747961246935911712379960628525958807583178594465 : Int) = (448811263528760332357898373380787653220040283475485479323518707462033641568 : Int) * 5 * 437565652468241524193604831349592249387182342475992125705191761516635718893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH3)) = N3.frac (448811263528760332357898373380787653220040283475485479323518707462033641568) (2187828262341207620968024156747961246935911712379960628525958807583178594465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2187828262341207620968024156747961246935911712379960628525958807583178594465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2187828262341207620968024156747961246935911712379960628525958807583178594465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (448811263528760332357898373380787653220040283475485479323518707462033641568 : Int) * 2187828262341207620968024156747961246935911712379960628525958807583178594465 = (448811263528760332357898373380787653220040283475485479323518707462033641568 : Int) * 2187828262341207620968024156747961246935911712379960628525958807583178594465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH3)) = q11EdgeS001G008082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 2 3 q11EdgeS001G008082P04LogH3 q11EdgeS001G008082P04LogH2 q11EdgeS001G008082P04LogH3_exact hBridge32
theorem q11EdgeS001G008082P04LogH1_exact : hsum (q11EdgeS001G008082P04LogY ^ 2) 1 5 = q11EdgeS001G008082P04LogH1 := by
  have hBridge1 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt2 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge6 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge8 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P04LogH1 = N3.frac (639122359921654885432159866757888785002028357971034570701057474470715324327203622217601219788217027) (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P04LogH2 = N3.frac (448811263528760332357898373380787653220040283475485479323518707462033641568) (2187828262341207620968024156747961246935911712379960628525958807583178594465) := rfl
  have hInt19 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2187828262341207620968024156747961246935911712379960628525958807583178594465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30026900852016403208329 : Int) * (448811263528760332357898373380787653220040283475485479323518707462033641568 : Int) * (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 : Int) = (13476411311246292094837245812011764791711083419286255788660612865211434808998670360616646418219872 : Int) * 857899990661380241905801 * 2187828262341207620968024156747961246935911712379960628525958807583178594465 := rfl
  have hBridge23 : ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH2) = N3.frac (13476411311246292094837245812011764791711083419286255788660612865211434808998670360616646418219872) (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 + (13476411311246292094837245812011764791711083419286255788660612865211434808998670360616646418219872 : Int) * 3) * (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 : Int) = (639122359921654885432159866757888785002028357971034570701057474470715324327203622217601219788217027 : Int) * 3 * 1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH2)) = N3.frac (639122359921654885432159866757888785002028357971034570701057474470715324327203622217601219788217027) (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (639122359921654885432159866757888785002028357971034570701057474470715324327203622217601219788217027 : Int) * 1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 = (639122359921654885432159866757888785002028357971034570701057474470715324327203622217601219788217027 : Int) * 1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH2)) = q11EdgeS001G008082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 1 4 q11EdgeS001G008082P04LogH2 q11EdgeS001G008082P04LogH1 q11EdgeS001G008082P04LogH2_exact hBridge32
theorem q11EdgeS001G008082P04LogH0_exact : hsum (q11EdgeS001G008082P04LogY ^ 2) 0 6 = q11EdgeS001G008082P04LogH0 := by
  have hBridge1 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt2 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge6 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge8 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P04LogH0 = N3.frac (1629415824144274018267868959326780330889000352734923202980806952210535389871079108606734789619593023354169539904146790006348) (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P04LogH1 = N3.frac (639122359921654885432159866757888785002028357971034570701057474470715324327203622217601219788217027) (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465) := rfl
  have hInt19 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30026900852016403208329 : Int) * (639122359921654885432159866757888785002028357971034570701057474470715324327203622217601219788217027 : Int) * (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 : Int) = (19190863733674273389850400516556841581589512655233219904148401585296560746424312513217768118632291833366037645153346017883 : Int) * 857899990661380241905801 * 1876937845831225780011967862837631060630951823655244944737190584816511668554614855570953720109991465 := rfl
  have hBridge23 : ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH1) = N3.frac (19190863733674273389850400516556841581589512655233219904148401585296560746424312513217768118632291833366037645153346017883) (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 + (19190863733674273389850400516556841581589512655233219904148401585296560746424312513217768118632291833366037645153346017883 : Int) * 1) * (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 : Int) = (1629415824144274018267868959326780330889000352734923202980806952210535389871079108606734789619593023354169539904146790006348 : Int) * 1 * 1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH1)) = N3.frac (1629415824144274018267868959326780330889000352734923202980806952210535389871079108606734789619593023354169539904146790006348) (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1629415824144274018267868959326780330889000352734923202980806952210535389871079108606734789619593023354169539904146790006348 : Int) * 1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 = (1629415824144274018267868959326780330889000352734923202980806952210535389871079108606734789619593023354169539904146790006348 : Int) * 1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P04LogY ^ 2) * q11EdgeS001G008082P04LogH1)) = q11EdgeS001G008082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 0 5 q11EdgeS001G008082P04LogH1 q11EdgeS001G008082P04LogH0 q11EdgeS001G008082P04LogH1_exact hBridge32
theorem q11EdgeS001G008082P04LogP0_exact : (q11EdgeS001G008082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P04LogP0 := by
  have hBridge1 : q11EdgeS001G008082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082P04LogP1_exact : (q11EdgeS001G008082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P04LogP1 := by
  have hBridge1 : q11EdgeS001G008082P04LogP1 = N3.frac (30026900852016403208329) (857899990661380241905801) := rfl
  have hBridge2 : q11EdgeS001G008082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt4 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge8 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge10 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30026900852016403208329 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 1 * 857899990661380241905801 := rfl
  have hBridge15 : (q11EdgeS001G008082P04LogP0 * (q11EdgeS001G008082P04LogY ^ 2)) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30026900852016403208329 : Int) * 857899990661380241905801 = (30026900852016403208329 : Int) * 857899990661380241905801 := rfl
  have hBridge19 : (q11EdgeS001G008082P04LogP0 * (q11EdgeS001G008082P04LogY ^ 2)) = q11EdgeS001G008082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 0 q11EdgeS001G008082P04LogP0 q11EdgeS001G008082P04LogP1 q11EdgeS001G008082P04LogP0_exact hBridge19
theorem q11EdgeS001G008082P04LogP2_exact : (q11EdgeS001G008082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P04LogP2 := by
  have hBridge1 : q11EdgeS001G008082P04LogP2 = N3.frac (901614774776823400924299436257859484574972241) (735992393976796306271792342067355849176557451601) := rfl
  have hBridge2 : q11EdgeS001G008082P04LogP1 = N3.frac (30026900852016403208329) (857899990661380241905801) := rfl
  have hBridge3 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt4 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge8 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge10 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge9.trans hBridge8
  have hInt11 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (735992393976796306271792342067355849176557451601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30026900852016403208329 : Int) * (30026900852016403208329 : Int) * (735992393976796306271792342067355849176557451601 : Int) = (901614774776823400924299436257859484574972241 : Int) * 857899990661380241905801 * 857899990661380241905801 := rfl
  have hBridge15 : (q11EdgeS001G008082P04LogP1 * (q11EdgeS001G008082P04LogY ^ 2)) = N3.frac (901614774776823400924299436257859484574972241) (735992393976796306271792342067355849176557451601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (735992393976796306271792342067355849176557451601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (735992393976796306271792342067355849176557451601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (901614774776823400924299436257859484574972241 : Int) * 735992393976796306271792342067355849176557451601 = (901614774776823400924299436257859484574972241 : Int) * 735992393976796306271792342067355849176557451601 := rfl
  have hBridge19 : (q11EdgeS001G008082P04LogP1 * (q11EdgeS001G008082P04LogY ^ 2)) = q11EdgeS001G008082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 1 q11EdgeS001G008082P04LogP1 q11EdgeS001G008082P04LogP2 q11EdgeS001G008082P04LogP1_exact hBridge19
theorem q11EdgeS001G008082P04LogP3_exact : (q11EdgeS001G008082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P04LogP3 := by
  have hBridge1 : q11EdgeS001G008082P04LogP3 = N3.frac (27072697448936776062050552978800444223891829766448341163688514995289) (631407867919540438951810723448185064050768170961027598420190132058637401) := rfl
  have hBridge2 : q11EdgeS001G008082P04LogP2 = N3.frac (901614774776823400924299436257859484574972241) (735992393976796306271792342067355849176557451601) := rfl
  have hBridge3 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt4 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge8 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge10 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge9.trans hBridge8
  have hInt11 : (735992393976796306271792342067355849176557451601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (631407867919540438951810723448185064050768170961027598420190132058637401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (901614774776823400924299436257859484574972241 : Int) * (30026900852016403208329 : Int) * (631407867919540438951810723448185064050768170961027598420190132058637401 : Int) = (27072697448936776062050552978800444223891829766448341163688514995289 : Int) * 735992393976796306271792342067355849176557451601 * 857899990661380241905801 := rfl
  have hBridge15 : (q11EdgeS001G008082P04LogP2 * (q11EdgeS001G008082P04LogY ^ 2)) = N3.frac (27072697448936776062050552978800444223891829766448341163688514995289) (631407867919540438951810723448185064050768170961027598420190132058637401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (631407867919540438951810723448185064050768170961027598420190132058637401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (631407867919540438951810723448185064050768170961027598420190132058637401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27072697448936776062050552978800444223891829766448341163688514995289 : Int) * 631407867919540438951810723448185064050768170961027598420190132058637401 = (27072697448936776062050552978800444223891829766448341163688514995289 : Int) * 631407867919540438951810723448185064050768170961027598420190132058637401 := rfl
  have hBridge19 : (q11EdgeS001G008082P04LogP2 * (q11EdgeS001G008082P04LogY ^ 2)) = q11EdgeS001G008082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 2 q11EdgeS001G008082P04LogP2 q11EdgeS001G008082P04LogP3 q11EdgeS001G008082P04LogP2_exact hBridge19
theorem q11EdgeS001G008082P04LogP4_exact : (q11EdgeS001G008082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P04LogP4 := by
  have hBridge1 : q11EdgeS001G008082P04LogP4 = N3.frac (812909202095861986728001850883509632055796977177128898704765397929182499087760365920562081) (541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201) := rfl
  have hBridge2 : q11EdgeS001G008082P04LogP3 = N3.frac (27072697448936776062050552978800444223891829766448341163688514995289) (631407867919540438951810723448185064050768170961027598420190132058637401) := rfl
  have hBridge3 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt4 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge8 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge10 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge9.trans hBridge8
  have hInt11 : (631407867919540438951810723448185064050768170961027598420190132058637401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27072697448936776062050552978800444223891829766448341163688514995289 : Int) * (30026900852016403208329 : Int) * (541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201 : Int) = (812909202095861986728001850883509632055796977177128898704765397929182499087760365920562081 : Int) * 631407867919540438951810723448185064050768170961027598420190132058637401 * 857899990661380241905801 := rfl
  have hBridge15 : (q11EdgeS001G008082P04LogP3 * (q11EdgeS001G008082P04LogY ^ 2)) = N3.frac (812909202095861986728001850883509632055796977177128898704765397929182499087760365920562081) (541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (812909202095861986728001850883509632055796977177128898704765397929182499087760365920562081 : Int) * 541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201 = (812909202095861986728001850883509632055796977177128898704765397929182499087760365920562081 : Int) * 541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201 := rfl
  have hBridge19 : (q11EdgeS001G008082P04LogP3 * (q11EdgeS001G008082P04LogY ^ 2)) = q11EdgeS001G008082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 3 q11EdgeS001G008082P04LogP3 q11EdgeS001G008082P04LogP4 q11EdgeS001G008082P04LogP3_exact hBridge19
theorem q11EdgeS001G008082P04LogP5_exact : (q11EdgeS001G008082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P04LogP5 := by
  have hBridge1 : q11EdgeS001G008082P04LogP5 = N3.frac (24409144013024212793951991056148763570944356566744245657800706727199429622609063919953154700034017263679420772649) (464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001) := rfl
  have hBridge2 : q11EdgeS001G008082P04LogP4 = N3.frac (812909202095861986728001850883509632055796977177128898704765397929182499087760365920562081) (541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201) := rfl
  have hBridge3 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt4 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge8 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge10 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge9.trans hBridge8
  have hInt11 : (541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (812909202095861986728001850883509632055796977177128898704765397929182499087760365920562081 : Int) * (30026900852016403208329 : Int) * (464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001 : Int) = (24409144013024212793951991056148763570944356566744245657800706727199429622609063919953154700034017263679420772649 : Int) * 541684803991695751807205732420672744770837467144370835421988624766670034214896062213839457463201 * 857899990661380241905801 := rfl
  have hBridge15 : (q11EdgeS001G008082P04LogP4 * (q11EdgeS001G008082P04LogY ^ 2)) = N3.frac (24409144013024212793951991056148763570944356566744245657800706727199429622609063919953154700034017263679420772649) (464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24409144013024212793951991056148763570944356566744245657800706727199429622609063919953154700034017263679420772649 : Int) * 464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001 = (24409144013024212793951991056148763570944356566744245657800706727199429622609063919953154700034017263679420772649 : Int) * 464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001 := rfl
  have hBridge19 : (q11EdgeS001G008082P04LogP4 * (q11EdgeS001G008082P04LogY ^ 2)) = q11EdgeS001G008082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 4 q11EdgeS001G008082P04LogP4 q11EdgeS001G008082P04LogP5 q11EdgeS001G008082P04LogP4_exact hBridge19
theorem q11EdgeS001G008082P04LogP6_exact : (q11EdgeS001G008082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P04LogP6 := by
  have hBridge1 : q11EdgeS001G008082P04LogP6 = N3.frac (732930947161667822513724539942750110367654015543834551060344506327933543545443823895793470986541906380223731741683672460951811692193521) (398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801) := rfl
  have hBridge2 : q11EdgeS001G008082P04LogP5 = N3.frac (24409144013024212793951991056148763570944356566744245657800706727199429622609063919953154700034017263679420772649) (464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001) := rfl
  have hBridge3 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hInt4 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge8 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge10 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge9.trans hBridge8
  have hInt11 : (464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24409144013024212793951991056148763570944356566744245657800706727199429622609063919953154700034017263679420772649 : Int) * (30026900852016403208329 : Int) * (398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801 : Int) = (732930947161667822513724539942750110367654015543834551060344506327933543545443823895793470986541906380223731741683672460951811692193521 : Int) * 464711388285887372259168415241045740059858828305826834942758600469044395129770503923092935498112765229669120421065929001 * 857899990661380241905801 := rfl
  have hBridge15 : (q11EdgeS001G008082P04LogP5 * (q11EdgeS001G008082P04LogY ^ 2)) = N3.frac (732930947161667822513724539942750110367654015543834551060344506327933543545443823895793470986541906380223731741683672460951811692193521) (398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (732930947161667822513724539942750110367654015543834551060344506327933543545443823895793470986541906380223731741683672460951811692193521 : Int) * 398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801 = (732930947161667822513724539942750110367654015543834551060344506327933543545443823895793470986541906380223731741683672460951811692193521 : Int) * 398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801 := rfl
  have hBridge19 : (q11EdgeS001G008082P04LogP5 * (q11EdgeS001G008082P04LogY ^ 2)) = q11EdgeS001G008082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04LogY ^ 2) 5 q11EdgeS001G008082P04LogP5 q11EdgeS001G008082P04LogP6 q11EdgeS001G008082P04LogP5_exact hBridge19
def q11EdgeS001G008082P04LogPositive : QI := ⟨((1107941295355 : Rat) / 1099511627776), ((1107941296925 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082P04LogPositive_exact : logPos q11EdgeS001G008082P04LogArgument q11EdgeS001G008082P04LogK = q11EdgeS001G008082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082P04LogArgument q11EdgeS001G008082P04LogK q11EdgeS001G008082P04LogDown q11EdgeS001G008082P04LogUp q11EdgeS001G008082P04LogY q11EdgeS001G008082P04LogH0 q11EdgeS001G008082P04LogP6 q11EdgeS001G008082P04LogPositive
    q11EdgeS001G008082P04LogDown_exact q11EdgeS001G008082P04LogUp_exact q11EdgeS001G008082P04LogY_exact q11EdgeS001G008082P04LogH0_exact q11EdgeS001G008082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P04LogDown = N3.frac (376473094461) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G008082P04LogUp = N3.frac (752946188923) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082P04LogY = N3.frac (-173282719427) (926228908349) := rfl
  have hBridge7 : q11EdgeS001G008082P04LogH0 = N3.frac (1629415824144274018267868959326780330889000352734923202980806952210535389871079108606734789619593023354169539904146790006348) (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465) := rfl
  have hBridge8 : q11EdgeS001G008082P04LogP6 = N3.frac (732930947161667822513724539942750110367654015543834551060344506327933543545443823895793470986541906380223731741683672460951811692193521) (398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376473094461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376473094460 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926228908349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926228908348 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-173282719427 : Int) * 1 < (0 : Int) * 926228908349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173282719426 rfl
  have hBridge16 : q11EdgeS001G008082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G008082P04LogY) = N3.frac (173282719427) (926228908349) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173282719427) (926228908349))
  have hInt18 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-173282719427 : Int) * (1629415824144274018267868959326780330889000352734923202980806952210535389871079108606734789619593023354169539904146790006348 : Int) * (1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285 : Int) = (-282349605085106207076117009408224950884700869603469729486515341165949201396484258878422085432251809927807218833799948686492688032922596 : Int) * 926228908349 * 1610224960410599744878018558810223489307410840079689983076658550625238829124654796093517021500960731520803502258993443988465 := rfl
  have hBridge22 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogH0) = N3.frac (-282349605085106207076117009408224950884700869603469729486515341165949201396484258878422085432251809927807218833799948686492688032922596) (1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-282349605085106207076117009408224950884700869603469729486515341165949201396484258878422085432251809927807218833799948686492688032922596 : Int) * (1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285 : Int) = (-564699210170212414152234018816449901769401739206939458973030682331898402792968517756844170864503619855614437667599897372985376065845192 : Int) * 1 * 1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogH0)) = N3.frac (-564699210170212414152234018816449901769401739206939458973030682331898402792968517756844170864503619855614437667599897372985376065845192) (1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369265139632132113356566198130613334490541574298062906038401773708740133679577630479159607712104322819445359939181065579407163618735389493555489330043453549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173282719427 : Int) * (732930947161667822513724539942750110367654015543834551060344506327933543545443823895793470986541906380223731741683672460951811692193521 : Int) * (369265139632132113356566198130613334490541574298062906038401773708740133679577630479159607712104322819445359939181065579407163618735389493555489330043453549 : Int) = (127004267676380647298019763311664222017611474591692179331098182435984134278887028960324778118499406056262010088881085855638079398825707985630232467 : Int) * 926228908349 * 398675895670699824203167668227979576598333402551547817321969814251762339192411142172004114445189489678586265892442280351440734536092208796034801 := rfl
  have hBridge32 : ((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) = N3.frac (127004267676380647298019763311664222017611474591692179331098182435984134278887028960324778118499406056262010088881085855638079398825707985630232467) (369265139632132113356566198130613334490541574298062906038401773708740133679577630479159607712104322819445359939181065579407163618735389493555489330043453549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926228908349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-173282719427 : Int) * (-173282719427 : Int) * (857899990661380241905801 : Int) = (30026900852016403208329 : Int) * 926228908349 * 926228908349 := rfl
  have hBridge37 : (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) = N3.frac (30026900852016403208329) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G008082P04LogY ^ 2) = (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogY) := pow_two q11EdgeS001G008082P04LogY
  have hBridge39 : (q11EdgeS001G008082P04LogY ^ 2) = N3.frac (30026900852016403208329) (857899990661380241905801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 857899990661380241905801 - (30026900852016403208329 : Int) * 1) * (857899990661380241905801 : Int) = (827873089809363838697472 : Int) * 1 * 857899990661380241905801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2)) = N3.frac (827873089809363838697472) (857899990661380241905801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (369265139632132113356566198130613334490541574298062906038401773708740133679577630479159607712104322819445359939181065579407163618735389493555489330043453549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (857899990661380241905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (356340687065939582815321647083069423024878345280598075542391361572288193015997934782451014853100903431265474510192087533714405742564963407082454241119305728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (827873089809363838697472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (127004267676380647298019763311664222017611474591692179331098182435984134278887028960324778118499406056262010088881085855638079398825707985630232467 : Int) * 857899990661380241905801 * (356340687065939582815321647083069423024878345280598075542391361572288193015997934782451014853100903431265474510192087533714405742564963407082454241119305728 : Int) = (127004267676380647298019763311664222017611474591692179331098182435984134278887028960324778118499406056262010088881085855638079398825707985630232467 : Int) * 369265139632132113356566198130613334490541574298062906038401773708740133679577630479159607712104322819445359939181065579407163618735389493555489330043453549 * (827873089809363838697472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) / ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2))) = N3.frac (127004267676380647298019763311664222017611474591692179331098182435984134278887028960324778118499406056262010088881085855638079398825707985630232467) (356340687065939582815321647083069423024878345280598075542391361572288193015997934782451014853100903431265474510192087533714405742564963407082454241119305728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (356340687065939582815321647083069423024878345280598075542391361572288193015997934782451014853100903431265474510192087533714405742564963407082454241119305728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (178170343532969791407660823541534711512439172640299037771195680786144096507998967391225507426550451715632737255096043766857202871282481703541227120559652864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (127004267676380647298019763311664222017611474591692179331098182435984134278887028960324778118499406056262010088881085855638079398825707985630232467 : Int) * (178170343532969791407660823541534711512439172640299037771195680786144096507998967391225507426550451715632737255096043766857202871282481703541227120559652864 : Int) = (127004267676380647298019763311664222017611474591692179331098182435984134278887028960324778118499406056262010088881085855638079398825707985630232467 : Int) * 1 * 356340687065939582815321647083069423024878345280598075542391361572288193015997934782451014853100903431265474510192087533714405742564963407082454241119305728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) / ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2)))) = N3.frac (127004267676380647298019763311664222017611474591692179331098182435984134278887028960324778118499406056262010088881085855638079398825707985630232467) (178170343532969791407660823541534711512439172640299037771195680786144096507998967391225507426550451715632737255096043766857202871282481703541227120559652864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G008082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G008082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G008082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G008082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((752946188923 : Int) * 549755813888 - (376473094461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G008082P04LogUp - q11EdgeS001G008082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752946188922 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376473094461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (752946188922 : Int) = (1 : Int) * 1099511627776 * (376473094461 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G008082P04LogUp - q11EdgeS001G008082P04LogDown) / q11EdgeS001G008082P04LogDown) = N3.frac (1) (752946188922) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (178170343532969791407660823541534711512439172640299037771195680786144096507998967391225507426550451715632737255096043766857202871282481703541227120559652864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-564699210170212414152234018816449901769401739206939458973030682331898402792968517756844170864503619855614437667599897372985376065845192 : Int) * 178170343532969791407660823541534711512439172640299037771195680786144096507998967391225507426550451715632737255096043766857202871282481703541227120559652864 - (127004267676380647298019763311664222017611474591692179331098182435984134278887028960324778118499406056262010088881085855638079398825707985630232467 : Int) * 1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285) * (68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640 : Int) = (-25972182267592259030026045527392861033802628761334545975096124890810832672694047889209878169886611749915232652622766002055435981673978546764272548154532486163 : Int) * 1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285 * 178170343532969791407660823541534711512439172640299037771195680786144096507998967391225507426550451715632737255096043766857202871282481703541227120559652864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) / ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2))))) = N3.frac (-25972182267592259030026045527392861033802628761334545975096124890810832672694047889209878169886611749915232652622766002055435981673978546764272548154532486163) (68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G008082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6541784502047860116190854746197782891491802355433953241530450544611499515111885304033453021928970709850178131409833607696535406631827874742829555646464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25972182267592259030026045527392861033802628761334545975096124890810832672694047889209878169886611749915232652622766002055435981673978546764272548154532486163 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640) * (6541784502047860116190854746197782891491802355433953241530450544611499515111885304033453021928970709850178131409833607696535406631827874742829555646464000000000000000000000 : Int) = (6591938649887982459064948457892728631030606216689340313076079152338667071460761004910258213597396430168959911078172902081224838326279311743566067658133971447238076682731101 : Int) * 68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) / ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2))))) + ((q11EdgeS001G008082P04LogK : Rat) * L2.lo)) = N3.frac (6591938649887982459064948457892728631030606216689340313076079152338667071460761004910258213597396430168959911078172902081224838326279311743566067658133971447238076682731101) (6541784502047860116190854746197782891491802355433953241530450544611499515111885304033453021928970709850178131409833607696535406631827874742829555646464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (178170343532969791407660823541534711512439172640299037771195680786144096507998967391225507426550451715632737255096043766857202871282481703541227120559652864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-564699210170212414152234018816449901769401739206939458973030682331898402792968517756844170864503619855614437667599897372985376065845192 : Int) * 178170343532969791407660823541534711512439172640299037771195680786144096507998967391225507426550451715632737255096043766857202871282481703541227120559652864 + (127004267676380647298019763311664222017611474591692179331098182435984134278887028960324778118499406056262010088881085855638079398825707985630232467 : Int) * 1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285) * (68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640 : Int) = (-25972182169798972919212947107917643283821177807773710539493146805865232196986264494466865870436532598670689989301018233616999872832657409668477399219253486573 : Int) * 1491436907277421544506745033892955558761920816482660269191443733728231512107535959027165460540884819811230302480683453092983813498194285 * 178170343532969791407660823541534711512439172640299037771195680786144096507998967391225507426550451715632737255096043766857202871282481703541227120559652864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) / ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2))))) = N3.frac (-25972182169798972919212947107917643283821177807773710539493146805865232196986264494466865870436532598670689989301018233616999872832657409668477399219253486573) (68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752946188922 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7621731362243707743549935229276762659143231274057236615767815233629497461731066938402424484357991545613178204801330761137780345049306161762596937935051816960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-25972182169798972919212947107917643283821177807773710539493146805865232196986264494466865870436532598670689989301018233616999872832657409668477399219253486573 : Int) * 752946188922 + (1 : Int) * 68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640) * (7621731362243707743549935229276762659143231274057236615767815233629497461731066938402424484357991545613178204801330761137780345049306161762596937935051816960 : Int) = (-2885798018856430002001155845677190344725642917798597793424082553963683289522899493563706487365377622463887820011039221741853361707904803699804775227219211717 : Int) * 68595582260193369691949417063490863932289081466515129541910337102665477155579602445621820359221923910518603843211976850240023105443755455863372441415466352640 * 752946188922 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) / ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2))))) + ((q11EdgeS001G008082P04LogUp - q11EdgeS001G008082P04LogDown) / q11EdgeS001G008082P04LogDown)) = N3.frac (-2885798018856430002001155845677190344725642917798597793424082553963683289522899493563706487365377622463887820011039221741853361707904803699804775227219211717) (7621731362243707743549935229276762659143231274057236615767815233629497461731066938402424484357991545613178204801330761137780345049306161762596937935051816960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G008082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7621731362243707743549935229276762659143231274057236615767815233629497461731066938402424484357991545613178204801330761137780345049306161762596937935051816960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (726864944671984457354539416244198099054644706159328137947827838290166612790209478225939224658774523316686459045537067521837267403536430526981061738496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2885798018856430002001155845677190344725642917798597793424082553963683289522899493563706487365377622463887820011039221741853361707904803699804775227219211717 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7621731362243707743549935229276762659143231274057236615767815233629497461731066938402424484357991545613178204801330761137780345049306161762596937935051816960) * (726864944671984457354539416244198099054644706159328137947827838290166612790209478225939224658774523316686459045537067521837267403536430526981061738496000000000000000000000 : Int) = (732437628802551692985086526051116443642205458513753304411406917577292282923721339291356827457432301248338052860142592789618355377169988664783106347480370882503910910707531 : Int) * 7621731362243707743549935229276762659143231274057236615767815233629497461731066938402424484357991545613178204801330761137780345049306161762596937935051816960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) / ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2))))) + ((q11EdgeS001G008082P04LogUp - q11EdgeS001G008082P04LogDown) / q11EdgeS001G008082P04LogDown)) + ((q11EdgeS001G008082P04LogK : Rat) * L2.hi)) = N3.frac (732437628802551692985086526051116443642205458513753304411406917577292282923721339291356827457432301248338052860142592789618355377169988664783106347480370882503910910707531) (726864944671984457354539416244198099054644706159328137947827838290166612790209478225939224658774523316686459045537067521837267403536430526981061738496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6541784502047860116190854746197782891491802355433953241530450544611499515111885304033453021928970709850178131409833607696535406631827874742829555646464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107941295355 : Int) * 6541784502047860116190854746197782891491802355433953241530450544611499515111885304033453021928970709850178131409833607696535406631827874742829555646464000000000000000000000 ≤ (6591938649887982459064948457892728631030606216689340313076079152338667071460761004910258213597396430168959911078172902081224838326279311743566067658133971447238076682731101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5693566288700349936153714070217035745027267768148687442076120965935645113571589863424216577384409646745643054989043986680764338834014364871852647261524192837183169810661376 rfl
  have hInt115 : (6591938649887982459064948457892728631030606216689340313076079152338667071460761004910258213597396430168959911078172902081224838326279311743566067658133971447238076682731101 : Int) * 1099511627776 < ((1107941295355 : Int)+1) * 6541784502047860116190854746197782891491802355433953241530450544611499515111885304033453021928970709850178131409833607696535406631827874742829555646464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 848218213347510180037140675980747146464534587285265799454329578675854401540295440609236444544561063104535076420789621015771067797813509870976908384939807162816830189338623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) / ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2))))) + ((q11EdgeS001G008082P04LogK : Rat) * L2.lo))) = N3.frac (1107941295355) 1099511627776 := root129_rdn_cert (1107941295355 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (726864944671984457354539416244198099054644706159328137947827838290166612790209478225939224658774523316686459045537067521837267403536430526981061738496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107941296925 : Int)-1) * 726864944671984457354539416244198099054644706159328137947827838290166612790209478225939224658774523316686459045537067521837267403536430526981061738496000000000000000000000 < (732437628802551692985086526051116443642205458513753304411406917577292282923721339291356827457432301248338052860142592789618355377169988664783106347480370882503910910707531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617310206258315838393355374183015736892425278282506523836760681155162572382088418926914174902295909796164905322257896209873762926119749168088088043764724118123997671981055 rfl
  have hInt119 : (732437628802551692985086526051116443642205458513753304411406917577292282923721339291356827457432301248338052860142592789618355377169988664783106347480370882503910910707531 : Int) * 1099511627776 ≤ (1107941296925 : Int) * 726864944671984457354539416244198099054644706159328137947827838290166612790209478225939224658774523316686459045537067521837267403536430526981061738496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109554738413668618961184042061182362162219427876821614111067157135004040408121059299025049756478613520521553723279171311963504477416681358892973694731275881876002328018944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) / ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2))))) + ((q11EdgeS001G008082P04LogUp - q11EdgeS001G008082P04LogDown) / q11EdgeS001G008082P04LogDown)) + ((q11EdgeS001G008082P04LogK : Rat) * L2.hi))) = N3.frac (1107941296925) 1099511627776 := root129_rup_cert (1107941296925 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G008082P04LogPositive.lo = N3.frac (1107941295355) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G008082P04LogPositive.hi = N3.frac (1107941296925) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107941295355 : Int) * 1099511627776 = (1107941295355 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) / ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2))))) + ((q11EdgeS001G008082P04LogK : Rat) * L2.lo))) = q11EdgeS001G008082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107941296925 : Int) * 1099511627776 = (1107941296925 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G008082P04LogY * q11EdgeS001G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P04LogY) * q11EdgeS001G008082P04LogP6) / ((1 : Rat) - (q11EdgeS001G008082P04LogY ^ 2))))) + ((q11EdgeS001G008082P04LogUp - q11EdgeS001G008082P04LogDown) / q11EdgeS001G008082P04LogDown)) + ((q11EdgeS001G008082P04LogK : Rat) * L2.hi))) = q11EdgeS001G008082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G008082P04LogValue : QI := ⟨((1107941295355 : Rat) / 1099511627776), ((1107941296925 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082P04LogValue_exact : logI q11EdgeS001G008082P04LogArgument = q11EdgeS001G008082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082P04LogArgument q11EdgeS001G008082P04LogK q11EdgeS001G008082P04LogPositive q11EdgeS001G008082P04LogValue q11EdgeS001G008082P04LogK_exact q11EdgeS001G008082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P04LogArgument = N3.frac (4291867771187205878638654078020058203951401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (4291867771187205878638654078020058203951401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4291867771187205878638654078020058203951400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P04LogPositive.lo = N3.frac (1107941295355) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G008082P04LogPositive.hi = N3.frac (1107941296925) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G008082P04LogValue.lo = N3.frac (1107941295355) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G008082P04LogValue.hi = N3.frac (1107941296925) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1107941295355 : Int) * 1099511627776 = (1107941295355 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G008082P04LogPositive.lo = q11EdgeS001G008082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1107941296925 : Int) * 1099511627776 = (1107941296925 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G008082P04LogPositive.hi = q11EdgeS001G008082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082P04AtanMagnitude : Rat := ((2068941477335859269299 : Rat) / 106531378225000000000)
def q11EdgeS001G008082P04AtanReduced : Rat := ((106531378225000000000 : Rat) / 2068941477335859269299)
def q11EdgeS001G008082P04AtanRatio : Rat := ((106531378225000000000 : Rat) / 2068941477335859269299)
def q11EdgeS001G008082P04AtanDown : Rat := ((56614694211 : Rat) / 1099511627776)
def q11EdgeS001G008082P04AtanUp : Rat := ((14153673553 : Rat) / 274877906944)
def q11EdgeS001G008082P04AtanIndex : Nat := 0
theorem q11EdgeS001G008082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082P04AtanArgument = q11EdgeS001G008082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082P04AtanArgument = N3.frac (2068941477335859269299) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (2068941477335859269299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2068941477335859269299 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082P04AtanMagnitude = N3.frac (2068941477335859269299) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2068941477335859269299 : Int) * 106531378225000000000 = (2068941477335859269299 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082P04AtanArgument = q11EdgeS001G008082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082P04AtanMagnitude = q11EdgeS001G008082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G008082P04AtanMagnitude = N3.frac (2068941477335859269299) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (2068941477335859269299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1962410099110859269298 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2068941477335859269299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2068941477335859269299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (2068941477335859269299 : Int) = (106531378225000000000 : Int) * 1 * (2068941477335859269299 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082P04AtanMagnitude) = N3.frac (106531378225000000000) (2068941477335859269299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082P04AtanReduced = N3.frac (106531378225000000000) (2068941477335859269299) := rfl
  have hInt14 : (2068941477335859269299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2068941477335859269299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 2068941477335859269299 = (106531378225000000000 : Int) * 2068941477335859269299 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082P04AtanMagnitude) = q11EdgeS001G008082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082P04AtanIndex_exact : atIdx q11EdgeS001G008082P04AtanReduced = q11EdgeS001G008082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G008082P04AtanReduced = N3.frac (106531378225000000000) (2068941477335859269299) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2068941477335859269299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2068941477335859269298 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106531378225000000000 : Int) * 8 < (1 : Int) * 2068941477335859269299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216690451535859269298 rfl
  have hBridge13 : q11EdgeS001G008082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082P04AtanIndex]
theorem q11EdgeS001G008082P04AtanRatio_exact : (q11EdgeS001G008082P04AtanReduced - (q11EdgeS001G008082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082P04AtanReduced * ((q11EdgeS001G008082P04AtanIndex : Rat) / 4)) = q11EdgeS001G008082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G008082P04AtanReduced = N3.frac (106531378225000000000) (2068941477335859269299) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2068941477335859269299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2068941477335859269299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 1 - (0 : Int) * 2068941477335859269299) * (2068941477335859269299 : Int) = (106531378225000000000 : Int) * 2068941477335859269299 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082P04AtanReduced - ((q11EdgeS001G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (106531378225000000000) (2068941477335859269299) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2068941477335859269299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2068941477335859269299 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082P04AtanReduced * ((q11EdgeS001G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082P04AtanReduced * ((q11EdgeS001G008082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2068941477335859269299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2068941477335859269299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106531378225000000000 : Int) * 1 * (2068941477335859269299 : Int) = (106531378225000000000 : Int) * 2068941477335859269299 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P04AtanReduced - ((q11EdgeS001G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P04AtanReduced * ((q11EdgeS001G008082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106531378225000000000) (2068941477335859269299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082P04AtanRatio = N3.frac (106531378225000000000) (2068941477335859269299) := rfl
  have hInt35 : (2068941477335859269299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2068941477335859269299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106531378225000000000 : Int) * 2068941477335859269299 = (106531378225000000000 : Int) * 2068941477335859269299 := rfl
  have hBridge38 : ((q11EdgeS001G008082P04AtanReduced - ((q11EdgeS001G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P04AtanReduced * ((q11EdgeS001G008082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082P04AtanDown_exact : rdn q11EdgeS001G008082P04AtanRatio = q11EdgeS001G008082P04AtanDown := by
  have hBridge1 : q11EdgeS001G008082P04AtanRatio = N3.frac (106531378225000000000) (2068941477335859269299) := rfl
  have hInt2 : 0 < (2068941477335859269299 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56614694211 : Int) * 2068941477335859269299 ≤ (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1566212101307214671911 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 < ((56614694211 : Int)+1) * 2068941477335859269299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502729376028644597387 rfl
  have hBridge5 : (rdn q11EdgeS001G008082P04AtanRatio) = N3.frac (56614694211) 1099511627776 := root129_rdn_cert (56614694211 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56614694211 : Int) * 1099511627776 = (56614694211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082P04AtanRatio) = q11EdgeS001G008082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082P04AtanUp_exact : rup q11EdgeS001G008082P04AtanRatio = q11EdgeS001G008082P04AtanUp := by
  have hBridge1 : q11EdgeS001G008082P04AtanRatio = N3.frac (106531378225000000000) (2068941477335859269299) := rfl
  have hInt2 : 0 < (2068941477335859269299 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56614694212 : Int)-1) * 2068941477335859269299 < (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566212101307214671910 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 ≤ (56614694212 : Int) * 2068941477335859269299 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 502729376028644597388 rfl
  have hBridge5 : (rup q11EdgeS001G008082P04AtanRatio) = N3.frac (56614694212) 1099511627776 := root129_rup_cert (56614694212 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P04AtanUp = N3.frac (14153673553) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56614694212 : Int) * 274877906944 = (14153673553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082P04AtanRatio) = q11EdgeS001G008082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082P04AtanH0 : Rat := ((993288987536703951812065430897619950270577926516724159041899127326244598227650814785801023258236766297034483044502308855397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G008082P04AtanH1 : Rat := ((821049295834087982320906794249721660746085788616822815991264042236037898971091105258272957583622409 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G008082P04AtanH2 : Rat := ((135790109954255642211017956088056627062921421973494673892034043319356709077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G008082P04AtanH3 : Rat := ((16043438194540736898275639746046689547086030324535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G008082P04AtanH4 : Rat := ((13269337003355475589555247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G008082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P04AtanP1 : Rat := ((3205223600605036912521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G008082P04AtanP2 : Rat := ((10273458329875517182132959056712944206575441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G008082P04AtanP3 : Rat := ((32928731098749414243199090756555878769386182975329738849303996761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G008082P04AtanP4 : Rat := ((105543946055688650815699446749417197043636590116686485863336692697976877090020824344481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G008082P04AtanP5 : Rat := ((338291946798678161103455954446166147666469458920954049684377516711181704404309365937980729492580057966146601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G008082P04AtanP6 : Rat := ((1084301331773746805795189691309361491162674426902181704866014846284821390083638781915657776769272650423847011835236150208698491121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G008082P04AtanH6_exact : hsum (-q11EdgeS001G008082P04AtanDown ^ 2) 6 0 = q11EdgeS001G008082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge8 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (-3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082P04AtanH5_exact : hsum (-q11EdgeS001G008082P04AtanDown ^ 2) 5 1 = q11EdgeS001G008082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge8 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (-3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3205223600605036912521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH6)) = q11EdgeS001G008082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P04AtanDown ^ 2) 5 0 q11EdgeS001G008082P04AtanH6 q11EdgeS001G008082P04AtanH5 q11EdgeS001G008082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_097f37b98fbaeca8 : q11EdgeS001G008082P04AtanH4 = N3.frac (13269337003355475589555247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanH4_exact : hsum (-q11EdgeS001G008082P04AtanDown ^ 2) 4 2 = q11EdgeS001G008082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge8 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (-3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P04AtanH4 = N3.frac (13269337003355475589555247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_097f37b98fbaeca8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3205223600605036912521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3205223600605036912521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH5) = N3.frac (-3205223600605036912521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3205223600605036912521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13269337003355475589555247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH5)) = N3.frac (13269337003355475589555247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13269337003355475589555247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13269337003355475589555247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH5)) = q11EdgeS001G008082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P04AtanDown ^ 2) 4 1 q11EdgeS001G008082P04AtanH5 q11EdgeS001G008082P04AtanH4 q11EdgeS001G008082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_60d239606d2c4661 : q11EdgeS001G008082P04AtanH3 = N3.frac (16043438194540736898275639746046689547086030324535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanH3_exact : hsum (-q11EdgeS001G008082P04AtanDown ^ 2) 3 3 = q11EdgeS001G008082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge8 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (-3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P04AtanH3 = N3.frac (16043438194540736898275639746046689547086030324535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60d239606d2c4661
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P04AtanH4 = N3.frac (13269337003355475589555247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_097f37b98fbaeca8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3205223600605036912521 : Int) * (13269337003355475589555247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4725688014170743137841916261774809875603949743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH4) = N3.frac (-4725688014170743137841916261774809875603949743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4725688014170743137841916261774809875603949743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16043438194540736898275639746046689547086030324535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH4)) = N3.frac (16043438194540736898275639746046689547086030324535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16043438194540736898275639746046689547086030324535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16043438194540736898275639746046689547086030324535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH4)) = q11EdgeS001G008082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P04AtanDown ^ 2) 3 2 q11EdgeS001G008082P04AtanH4 q11EdgeS001G008082P04AtanH3 q11EdgeS001G008082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ae3fae02bf48f1ab : q11EdgeS001G008082P04AtanH2 = N3.frac (135790109954255642211017956088056627062921421973494673892034043319356709077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanH2_exact : hsum (-q11EdgeS001G008082P04AtanDown ^ 2) 2 4 = q11EdgeS001G008082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge8 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (-3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P04AtanH2 = N3.frac (135790109954255642211017956088056627062921421973494673892034043319356709077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae3fae02bf48f1ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P04AtanH3 = N3.frac (16043438194540736898275639746046689547086030324535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60d239606d2c4661
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3205223600605036912521 : Int) * (16043438194540736898275639746046689547086030324535 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-51422806735990233379190293829619731158967617185597176665926836035002735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH3) = N3.frac (-51422806735990233379190293829619731158967617185597176665926836035002735) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-51422806735990233379190293829619731158967617185597176665926836035002735 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135790109954255642211017956088056627062921421973494673892034043319356709077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH3)) = N3.frac (135790109954255642211017956088056627062921421973494673892034043319356709077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135790109954255642211017956088056627062921421973494673892034043319356709077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135790109954255642211017956088056627062921421973494673892034043319356709077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH3)) = q11EdgeS001G008082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P04AtanDown ^ 2) 2 3 q11EdgeS001G008082P04AtanH3 q11EdgeS001G008082P04AtanH2 q11EdgeS001G008082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7a81d72bd8ac5a67 : q11EdgeS001G008082P04AtanH1 = N3.frac (821049295834087982320906794249721660746085788616822815991264042236037898971091105258272957583622409) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanH1_exact : hsum (-q11EdgeS001G008082P04AtanDown ^ 2) 1 5 = q11EdgeS001G008082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge8 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (-3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P04AtanH1 = N3.frac (821049295834087982320906794249721660746085788616822815991264042236037898971091105258272957583622409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a81d72bd8ac5a67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P04AtanH2 = N3.frac (135790109954255642211017956088056627062921421973494673892034043319356709077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae3fae02bf48f1ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3205223600605036912521 : Int) * (135790109954255642211017956088056627062921421973494673892034043319356709077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-435237665154133133725520875185301125318484163496166812782325591838898484818502166855815295653117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH2) = N3.frac (-435237665154133133725520875185301125318484163496166812782325591838898484818502166855815295653117) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-435237665154133133725520875185301125318484163496166812782325591838898484818502166855815295653117 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821049295834087982320906794249721660746085788616822815991264042236037898971091105258272957583622409 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH2)) = N3.frac (821049295834087982320906794249721660746085788616822815991264042236037898971091105258272957583622409) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821049295834087982320906794249721660746085788616822815991264042236037898971091105258272957583622409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821049295834087982320906794249721660746085788616822815991264042236037898971091105258272957583622409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH2)) = q11EdgeS001G008082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P04AtanDown ^ 2) 1 4 q11EdgeS001G008082P04AtanH2 q11EdgeS001G008082P04AtanH1 q11EdgeS001G008082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7e8f3ae3446f8677 : q11EdgeS001G008082P04AtanH0 = N3.frac (993288987536703951812065430897619950270577926516724159041899127326244598227650814785801023258236766297034483044502308855397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanH0_exact : hsum (-q11EdgeS001G008082P04AtanDown ^ 2) 0 6 = q11EdgeS001G008082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge8 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (-3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P04AtanH0 = N3.frac (993288987536703951812065430897619950270577926516724159041899127326244598227650814785801023258236766297034483044502308855397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e8f3ae3446f8677
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P04AtanH1 = N3.frac (821049295834087982320906794249721660746085788616822815991264042236037898971091105258272957583622409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a81d72bd8ac5a67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3205223600605036912521 : Int) * (821049295834087982320906794249721660746085788616822815991264042236037898971091105258272957583622409 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-877215526755855205463450323539621346358803722526893397904724941904736248833045146612437754616298805788238165005476094363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH1) = N3.frac (-877215526755855205463450323539621346358803722526893397904724941904736248833045146612437754616298805788238165005476094363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-877215526755855205463450323539621346358803722526893397904724941904736248833045146612437754616298805788238165005476094363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993288987536703951812065430897619950270577926516724159041899127326244598227650814785801023258236766297034483044502308855397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH1)) = N3.frac (993288987536703951812065430897619950270577926516724159041899127326244598227650814785801023258236766297034483044502308855397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993288987536703951812065430897619950270577926516724159041899127326244598227650814785801023258236766297034483044502308855397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993288987536703951812065430897619950270577926516724159041899127326244598227650814785801023258236766297034483044502308855397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P04AtanDown ^ 2)) * q11EdgeS001G008082P04AtanH1)) = q11EdgeS001G008082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P04AtanDown ^ 2) 0 5 q11EdgeS001G008082P04AtanH1 q11EdgeS001G008082P04AtanH0 q11EdgeS001G008082P04AtanH1_exact hBridge33
theorem q11EdgeS001G008082P04AtanP0_exact : (q11EdgeS001G008082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G008082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d37c1c3cb272869d : q11EdgeS001G008082P04AtanP1 = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanP1_exact : (q11EdgeS001G008082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G008082P04AtanP1 = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d37c1c3cb272869d
  have hBridge2 : q11EdgeS001G008082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge10 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3205223600605036912521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P04AtanP0 * (q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3205223600605036912521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3205223600605036912521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P04AtanP0 * (q11EdgeS001G008082P04AtanDown ^ 2)) = q11EdgeS001G008082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04AtanDown ^ 2) 0 q11EdgeS001G008082P04AtanP0 q11EdgeS001G008082P04AtanP1 q11EdgeS001G008082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_299ff837a7833bbe : q11EdgeS001G008082P04AtanP2 = N3.frac (10273458329875517182132959056712944206575441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanP2_exact : (q11EdgeS001G008082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G008082P04AtanP2 = N3.frac (10273458329875517182132959056712944206575441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_299ff837a7833bbe
  have hBridge2 : q11EdgeS001G008082P04AtanP1 = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d37c1c3cb272869d
  have hBridge3 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge10 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3205223600605036912521 : Int) * (3205223600605036912521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10273458329875517182132959056712944206575441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P04AtanP1 * (q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (10273458329875517182132959056712944206575441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10273458329875517182132959056712944206575441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10273458329875517182132959056712944206575441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P04AtanP1 * (q11EdgeS001G008082P04AtanDown ^ 2)) = q11EdgeS001G008082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04AtanDown ^ 2) 1 q11EdgeS001G008082P04AtanP1 q11EdgeS001G008082P04AtanP2 q11EdgeS001G008082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3914f9f4e318de76 : q11EdgeS001G008082P04AtanP3 = N3.frac (32928731098749414243199090756555878769386182975329738849303996761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanP3_exact : (q11EdgeS001G008082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G008082P04AtanP3 = N3.frac (32928731098749414243199090756555878769386182975329738849303996761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3914f9f4e318de76
  have hBridge2 : q11EdgeS001G008082P04AtanP2 = N3.frac (10273458329875517182132959056712944206575441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_299ff837a7833bbe
  have hBridge3 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge10 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10273458329875517182132959056712944206575441 : Int) * (3205223600605036912521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (32928731098749414243199090756555878769386182975329738849303996761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P04AtanP2 * (q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (32928731098749414243199090756555878769386182975329738849303996761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32928731098749414243199090756555878769386182975329738849303996761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (32928731098749414243199090756555878769386182975329738849303996761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P04AtanP2 * (q11EdgeS001G008082P04AtanDown ^ 2)) = q11EdgeS001G008082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04AtanDown ^ 2) 2 q11EdgeS001G008082P04AtanP2 q11EdgeS001G008082P04AtanP3 q11EdgeS001G008082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e3ece1f024469140 : q11EdgeS001G008082P04AtanP4 = N3.frac (105543946055688650815699446749417197043636590116686485863336692697976877090020824344481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanP4_exact : (q11EdgeS001G008082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G008082P04AtanP4 = N3.frac (105543946055688650815699446749417197043636590116686485863336692697976877090020824344481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3ece1f024469140
  have hBridge2 : q11EdgeS001G008082P04AtanP3 = N3.frac (32928731098749414243199090756555878769386182975329738849303996761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3914f9f4e318de76
  have hBridge3 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge10 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32928731098749414243199090756555878769386182975329738849303996761 : Int) * (3205223600605036912521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (105543946055688650815699446749417197043636590116686485863336692697976877090020824344481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P04AtanP3 * (q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (105543946055688650815699446749417197043636590116686485863336692697976877090020824344481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105543946055688650815699446749417197043636590116686485863336692697976877090020824344481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (105543946055688650815699446749417197043636590116686485863336692697976877090020824344481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P04AtanP3 * (q11EdgeS001G008082P04AtanDown ^ 2)) = q11EdgeS001G008082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04AtanDown ^ 2) 3 q11EdgeS001G008082P04AtanP3 q11EdgeS001G008082P04AtanP4 q11EdgeS001G008082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c0712ddc82a355d : q11EdgeS001G008082P04AtanP5 = N3.frac (338291946798678161103455954446166147666469458920954049684377516711181704404309365937980729492580057966146601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanP5_exact : (q11EdgeS001G008082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G008082P04AtanP5 = N3.frac (338291946798678161103455954446166147666469458920954049684377516711181704404309365937980729492580057966146601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c0712ddc82a355d
  have hBridge2 : q11EdgeS001G008082P04AtanP4 = N3.frac (105543946055688650815699446749417197043636590116686485863336692697976877090020824344481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3ece1f024469140
  have hBridge3 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge10 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105543946055688650815699446749417197043636590116686485863336692697976877090020824344481 : Int) * (3205223600605036912521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (338291946798678161103455954446166147666469458920954049684377516711181704404309365937980729492580057966146601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P04AtanP4 * (q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (338291946798678161103455954446166147666469458920954049684377516711181704404309365937980729492580057966146601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338291946798678161103455954446166147666469458920954049684377516711181704404309365937980729492580057966146601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (338291946798678161103455954446166147666469458920954049684377516711181704404309365937980729492580057966146601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P04AtanP4 * (q11EdgeS001G008082P04AtanDown ^ 2)) = q11EdgeS001G008082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04AtanDown ^ 2) 4 q11EdgeS001G008082P04AtanP4 q11EdgeS001G008082P04AtanP5 q11EdgeS001G008082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cef64c4be07be75d : q11EdgeS001G008082P04AtanP6 = N3.frac (1084301331773746805795189691309361491162674426902181704866014846284821390083638781915657776769272650423847011835236150208698491121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanP6_exact : (q11EdgeS001G008082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G008082P04AtanP6 = N3.frac (1084301331773746805795189691309361491162674426902181704866014846284821390083638781915657776769272650423847011835236150208698491121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cef64c4be07be75d
  have hBridge2 : q11EdgeS001G008082P04AtanP5 = N3.frac (338291946798678161103455954446166147666469458920954049684377516711181704404309365937980729492580057966146601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c0712ddc82a355d
  have hBridge3 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56614694211 : Int) * (56614694211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3205223600605036912521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P04AtanDown ^ 2) = (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanDown) := pow_two q11EdgeS001G008082P04AtanDown
  have hBridge10 : (q11EdgeS001G008082P04AtanDown ^ 2) = N3.frac (3205223600605036912521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (338291946798678161103455954446166147666469458920954049684377516711181704404309365937980729492580057966146601 : Int) * (3205223600605036912521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1084301331773746805795189691309361491162674426902181704866014846284821390083638781915657776769272650423847011835236150208698491121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P04AtanP5 * (q11EdgeS001G008082P04AtanDown ^ 2)) = N3.frac (1084301331773746805795189691309361491162674426902181704866014846284821390083638781915657776769272650423847011835236150208698491121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1084301331773746805795189691309361491162674426902181704866014846284821390083638781915657776769272650423847011835236150208698491121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1084301331773746805795189691309361491162674426902181704866014846284821390083638781915657776769272650423847011835236150208698491121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P04AtanP5 * (q11EdgeS001G008082P04AtanDown ^ 2)) = q11EdgeS001G008082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P04AtanDown ^ 2) 5 q11EdgeS001G008082P04AtanP5 q11EdgeS001G008082P04AtanP6 q11EdgeS001G008082P04AtanP5_exact hBridge19
def q11EdgeS001G008082P04AtanSeries : QI := ⟨((883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461 : Rat) / (5005 * 2 ^ 520)), ((883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G008082P04AtanShifted : QI := ⟨((883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461 : Rat) / (5005 * 2 ^ 520)), ((883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G008082P04AtanPositive : QI := ⟨((497840270940502634332499420602609757269033522984572679072213372904182968743277617492521601372694716828933970885612377051170962305364817279928612705767204820429673580446343673 : Rat) / (95462799072265625 * 2 ^ 520)), ((497840270940800646090321768943073663691171345586604313110893286854834974824362741909042253990541710555594457294820937031100821668221336822889305783225394007392847113485295111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G008082P04AtanValue : QI := ⟨((1670544086681 : Rat) / 1099511627776), ((1670544086683 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_32b37d6088f13b1f : q11EdgeS001G008082P04AtanSeries.lo = N3.frac (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e7a6be6ebe0c2df : q11EdgeS001G008082P04AtanSeries.hi = N3.frac (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanSeries_exact : atser q11EdgeS001G008082P04AtanRatio = q11EdgeS001G008082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082P04AtanRatio q11EdgeS001G008082P04AtanDown q11EdgeS001G008082P04AtanUp q11EdgeS001G008082P04AtanH0 q11EdgeS001G008082P04AtanP6 q11EdgeS001G008082P04AtanSeries
    q11EdgeS001G008082P04AtanDown_exact q11EdgeS001G008082P04AtanUp_exact q11EdgeS001G008082P04AtanH0_exact q11EdgeS001G008082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P04AtanDown = N3.frac (56614694211) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P04AtanUp = N3.frac (14153673553) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G008082P04AtanH0 = N3.frac (993288987536703951812065430897619950270577926516724159041899127326244598227650814785801023258236766297034483044502308855397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e8f3ae3446f8677
  have hBridge7 : q11EdgeS001G008082P04AtanP6 = N3.frac (1084301331773746805795189691309361491162674426902181704866014846284821390083638781915657776769272650423847011835236150208698491121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cef64c4be07be75d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (56614694211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56614694211 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (56614694211 : Int) * (993288987536703951812065430897619950270577926516724159041899127326244598227650814785801023258236766297034483044502308855397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (56234752292544284370675363710592704732261796019990766641593249830283091963649003443983122396455973410944078053686962520531778572006767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanH0) = N3.frac (56234752292544284370675363710592704732261796019990766641593249830283091963649003443983122396455973410944078053686962520531778572006767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56614694211 : Int) * (1084301331773746805795189691309361491162674426902181704866014846284821390083638781915657776769272650423847011835236150208698491121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (61387388330950733647832667068218985023833791536016689229748081248601332410337157352335481824716470604631598117297992559038328907112513600531 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanP6) = N3.frac (61387388330950733647832667068218985023833791536016689229748081248601332410337157352335481824716470604631598117297992559038328907112513600531) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (61387388330950733647832667068218985023833791536016689229748081248601332410337157352335481824716470604631598117297992559038328907112513600531 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (61387388330950733647832667068218985023833791536016689229748081248601332410337157352335481824716470604631598117297992559038328907112513600531 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanP6) / (13 : Rat)) = N3.frac (61387388330950733647832667068218985023833791536016689229748081248601332410337157352335481824716470604631598117297992559038328907112513600531) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((56234752292544284370675363710592704732261796019990766641593249830283091963649003443983122396455973410944078053686962520531778572006767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (61387388330950733647832667068218985023833791536016689229748081248601332410337157352335481824716470604631598117297992559038328907112513600531 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanH0) - ((q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanP6) / (13 : Rat))) = N3.frac (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((56234752292544284370675363710592704732261796019990766641593249830283091963649003443983122396455973410944078053686962520531778572006767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (61387388330950733647832667068218985023833791536016689229748081248601332410337157352335481824716470604631598117297992559038328907112513600531 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (883787372079166721217629004805815388817332590898923992381078268485639893398830040328314528150735631020569004914000657074083555592346285868691962088634549213331 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanH0) + ((q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanP6) / (13 : Rat))) = N3.frac (883787372079166721217629004805815388817332590898923992381078268485639893398830040328314528150735631020569004914000657074083555592346285868691962088634549213331) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14153673553 : Int) * 1099511627776 - (56614694211 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G008082P04AtanUp - q11EdgeS001G008082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((883787372079166721217629004805815388817332590898923992381078268485639893398830040328314528150735631020569004914000657074083555592346285868691962088634549213331 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanH0) + ((q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P04AtanUp - q11EdgeS001G008082P04AtanDown)) = N3.frac (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082P04AtanSeries.lo = N3.frac (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32b37d6088f13b1f
  have hBridge52 : q11EdgeS001G008082P04AtanSeries.hi = N3.frac (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e7a6be6ebe0c2df
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanH0) - ((q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanP6) / (13 : Rat))) = q11EdgeS001G008082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanH0) + ((q11EdgeS001G008082P04AtanDown * q11EdgeS001G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P04AtanUp - q11EdgeS001G008082P04AtanDown)) = q11EdgeS001G008082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f539d7f92c8afec8 : q11EdgeS001G008082P04AtanShifted.lo = N3.frac (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4769943b345134a3 : q11EdgeS001G008082P04AtanShifted.hi = N3.frac (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanShifted_exact : atanS q11EdgeS001G008082P04AtanReduced = q11EdgeS001G008082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082P04AtanReduced q11EdgeS001G008082P04AtanRatio q11EdgeS001G008082P04AtanIndex q11EdgeS001G008082P04AtanSeries q11EdgeS001G008082P04AtanShifted
    q11EdgeS001G008082P04AtanIndex_exact q11EdgeS001G008082P04AtanRatio_exact q11EdgeS001G008082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P04AtanSeries.lo = N3.frac (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32b37d6088f13b1f
  have hBridge5 : q11EdgeS001G008082P04AtanSeries.hi = N3.frac (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e7a6be6ebe0c2df
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082P04AtanSeries.lo) = N3.frac (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082P04AtanSeries.hi) = N3.frac (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082P04AtanShifted.lo = N3.frac (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f539d7f92c8afec8
  have hBridge17 : q11EdgeS001G008082P04AtanShifted.hi = N3.frac (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4769943b345134a3
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082P04AtanSeries.lo) = q11EdgeS001G008082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082P04AtanSeries.hi) = q11EdgeS001G008082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_42c03a11b5f341e4 : q11EdgeS001G008082P04AtanPositive.lo = N3.frac (497840270940502634332499420602609757269033522984572679072213372904182968743277617492521601372694716828933970885612377051170962305364817279928612705767204820429673580446343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9476d3c80c32f51 : q11EdgeS001G008082P04AtanPositive.hi = N3.frac (497840270940800646090321768943073663691171345586604313110893286854834974824362741909042253990541710555594457294820937031100821668221336822889305783225394007392847113485295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P04AtanPositive_exact : atanP q11EdgeS001G008082P04AtanMagnitude = q11EdgeS001G008082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082P04AtanMagnitude q11EdgeS001G008082P04AtanReduced q11EdgeS001G008082P04AtanShifted q11EdgeS001G008082P04AtanPositive
    q11EdgeS001G008082P04AtanReduced_exact q11EdgeS001G008082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P04AtanMagnitude = N3.frac (2068941477335859269299) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (2068941477335859269299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1962410099110859269298 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082P04AtanShifted.lo = N3.frac (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f539d7f92c8afec8
  have hBridge24 : q11EdgeS001G008082P04AtanShifted.hi = N3.frac (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4769943b345134a3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (883787372094791072711960545923880282952447388259195726085116449095689973981755025881107455079437763066401782229655590864346195739938002986966799956592531544211 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (497840270940502634332499420602609757269033522984572679072213372904182968743277617492521601372694716828933970885612377051170962305364817279928612705767204820429673580446343673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P04AtanShifted.hi) = N3.frac (497840270940502634332499420602609757269033522984572679072213372904182968743277617492521601372694716828933970885612377051170962305364817279928612705767204820429673580446343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (883787372079166673949339989973750479986178948370305524029058785752789186492807478905288572191124469722247999882318291507753005272892015409178703611999076804461 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (497840270940800646090321768943073663691171345586604313110893286854834974824362741909042253990541710555594457294820937031100821668221336822889305783225394007392847113485295111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P04AtanShifted.lo) = N3.frac (497840270940800646090321768943073663691171345586604313110893286854834974824362741909042253990541710555594457294820937031100821668221336822889305783225394007392847113485295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082P04AtanPositive.lo = N3.frac (497840270940502634332499420602609757269033522984572679072213372904182968743277617492521601372694716828933970885612377051170962305364817279928612705767204820429673580446343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42c03a11b5f341e4
  have hBridge46 : q11EdgeS001G008082P04AtanPositive.hi = N3.frac (497840270940800646090321768943073663691171345586604313110893286854834974824362741909042253990541710555594457294820937031100821668221336822889305783225394007392847113485295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9476d3c80c32f51
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (497840270940502634332499420602609757269033522984572679072213372904182968743277617492521601372694716828933970885612377051170962305364817279928612705767204820429673580446343673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (497840270940502634332499420602609757269033522984572679072213372904182968743277617492521601372694716828933970885612377051170962305364817279928612705767204820429673580446343673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P04AtanShifted.hi) = q11EdgeS001G008082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (497840270940800646090321768943073663691171345586604313110893286854834974824362741909042253990541710555594457294820937031100821668221336822889305783225394007392847113485295111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (497840270940800646090321768943073663691171345586604313110893286854834974824362741909042253990541710555594457294820937031100821668221336822889305783225394007392847113485295111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P04AtanShifted.lo) = q11EdgeS001G008082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082P04AtanValue_exact : atanI q11EdgeS001G008082P04AtanArgument = q11EdgeS001G008082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082P04AtanArgument q11EdgeS001G008082P04AtanMagnitude q11EdgeS001G008082P04AtanPositive q11EdgeS001G008082P04AtanValue
    q11EdgeS001G008082P04AtanMagnitude_exact q11EdgeS001G008082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P04AtanArgument = N3.frac (2068941477335859269299) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (2068941477335859269299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2068941477335859269299 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P04AtanPositive.lo = N3.frac (497840270940502634332499420602609757269033522984572679072213372904182968743277617492521601372694716828933970885612377051170962305364817279928612705767204820429673580446343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42c03a11b5f341e4
  have hBridge10 : q11EdgeS001G008082P04AtanPositive.hi = N3.frac (497840270940800646090321768943073663691171345586604313110893286854834974824362741909042253990541710555594457294820937031100821668221336822889305783225394007392847113485295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9476d3c80c32f51
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1670544086681 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (497840270940502634332499420602609757269033522984572679072213372904182968743277617492521601372694716828933970885612377051170962305364817279928612705767204820429673580446343673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 92748837349322073955188072317906851162362746444976399234230288582674264441601672516631408859145269658599239787511199544034496027303763607027399106248472568901416527748661248 rfl
  have hInt13 : (497840270940502634332499420602609757269033522984572679072213372904182968743277617492521601372694716828933970885612377051170962305364817279928612705767204820429673580446343673 : Int) * 1099511627776 < ((1670544086681 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 234917562501081727233132216334535823974523122363934386193047177363748728578506250427183927382677736472204517293657563563988151352939364237610786505448065031098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G008082P04AtanPositive.lo) = N3.frac (1670544086681) 1099511627776 := root129_rdn_cert (1670544086681 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1670544086683 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (497840270940800646090321768943073663691171345586604313110893286854834974824362741909042253990541710555594457294820937031100821668221336822889305783225394007392847113485295111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92749830438555597621229780845961707001602664150146747923950965370007063049598735743599813525854083816624502111951994797137884461727843743577659033792864447319828135344603135 rfl
  have hInt17 : (497840270940800646090321768943073663691171345586604313110893286854834974824362741909042253990541710555594457294820937031100821668221336822889305783225394007392847113485295111 : Int) * 1099511627776 ≤ (1670544086683 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 234916569411848203567090507806480968135283204658764037503326500576415929970509187200215522715968922314179254969216768310884762918515284101060526577903673152680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G008082P04AtanPositive.hi) = N3.frac (1670544086683) 1099511627776 := root129_rup_cert (1670544086683 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082P04AtanValue.lo = N3.frac (1670544086681) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G008082P04AtanValue.hi = N3.frac (1670544086683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670544086681 : Int) * 1099511627776 = (1670544086681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082P04AtanPositive.lo) = q11EdgeS001G008082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670544086683 : Int) * 1099511627776 = (1670544086683 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082P04AtanPositive.hi) = q11EdgeS001G008082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082P04 : EV := ⟨⟨((-379764807339 : Rat) / 549755813888), ((-189882403345 : Rat) / 274877906944)⟩, ⟨((1107941295355 : Rat) / 2199023255552), ((1107941296925 : Rat) / 2199023255552)⟩, ⟨((1670544086681 : Rat) / 1099511627776), ((1670544086683 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G008082P04AtU_exact : edge q11EdgeS001G008082P04U q11EdgeS001G008082Y = q11EdgeS001G008082P04 := by
  refine q11Edge082_exact q11EdgeS001G008082P04U q11EdgeS001G008082Y q11EdgeS001G008082P04LogArgument q11EdgeS001G008082P04AtanArgument q11EdgeS001G008082P04LogValue q11EdgeS001G008082P04AtanValue q11EdgeS001G008082P04
    q11EdgeS001G008082P04LogArgument_exact q11EdgeS001G008082P04AtanArgument_exact q11EdgeS001G008082P04LogValue_exact q11EdgeS001G008082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P04U = N3.frac (2068941477335859269299) (1251731307114131005000) := rfl
  have hBridge5 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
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
  have hInt17 : 0 < (1251731307114131005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251731307114131004999 rfl
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (2068941477335859269299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2068941477335859269299 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082P04LogValue.lo = N3.frac (1107941295355) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G008082P04LogValue.hi = N3.frac (1107941296925) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1107941295355 : Int) * (2199023255552 : Int) = (1107941295355 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.lo) = N3.frac (1107941295355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1107941296925 : Int) * (2199023255552 : Int) = (1107941296925 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.hi) = N3.frac (1107941296925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082P04AtanValue.lo = N3.frac (1670544086681) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G008082P04AtanValue.hi = N3.frac (1670544086683) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1107941295355 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091081960197 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1091081960197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2068941477335859269299 : Int) * (-1091081960197 : Int) * (2752586254046476700638521589760000 : Int) = (-2257384722624486380866085022091903 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2257384722624486380866085022091903) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (1670544086681 : Int) * (4300916021947619844747689984 : Int) = (556141762311721237253828125 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082P04AtanValue.lo) = N3.frac (556141762311721237253828125) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2257384722624486380866085022091903 : Int) * 4300916021947619844747689984 + (556141762311721237253828125 : Int) * 2752586254046476700638521589760000) * (2752586254046476700638521589760000 : Int) = (-1901453994744984789023635022091903 : Int) * 2752586254046476700638521589760000 * 4300916021947619844747689984 := rfl
  have hBridge57 : ((q11EdgeS001G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P04AtanValue.lo)) = N3.frac (-1901453994744984789023635022091903) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1107941296925 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091081958627 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1091081958627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2068941477335859269299 : Int) * (-1091081958627 : Int) * (2752586254046476700638521589760000 : Int) = (-2257384719376248261448785969292473 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2257384719376248261448785969292473) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (1670544086683 : Int) * (4300916021947619844747689984 : Int) = (556141762312387058367734375 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082P04AtanValue.hi) = N3.frac (556141762312387058367734375) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2257384719376248261448785969292473 : Int) * 4300916021947619844747689984 + (556141762312387058367734375 : Int) * 2752586254046476700638521589760000) * (2752586254046476700638521589760000 : Int) = (-1901453991496320544093435969292473 : Int) * 2752586254046476700638521589760000 * 4300916021947619844747689984 := rfl
  have hBridge77 : ((q11EdgeS001G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P04AtanValue.hi)) = N3.frac (-1901453991496320544093435969292473) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752586254046476700638521589760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-759529614678 : Int) * 2752586254046476700638521589760000 ≤ (-1901453994744984789023635022091903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643891347744178757206802297782272 rfl
  have hInt80 : (-1901453994744984789023635022091903 : Int) * 1099511627776 < ((-759529614678 : Int)+1) * 2752586254046476700638521589760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2108694906302297943431719291977727 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P04AtanValue.lo))) = N3.frac (-759529614678) 1099511627776 := root129_rdn_cert (-759529614678 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2752586254046476700638521589760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-759529613380 : Int)-1) * 2752586254046476700638521589760000 < (-1901453991496320544093435969292473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2483631890357014072238949324029951 rfl
  have hInt84 : (-1901453991496320544093435969292473 : Int) * 1099511627776 ≤ (-759529613380 : Int) * 2752586254046476700638521589760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268954363689462628399572265730048 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P04AtanValue.hi))) = N3.frac (-759529613380) 1099511627776 := root129_rup_cert (-759529613380 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082P04.g.lo = N3.frac (-379764807339) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-759529614678 : Int) * 549755813888 = (-379764807339 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P04AtanValue.lo))) = q11EdgeS001G008082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082P04.g.hi = N3.frac (-189882403345) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-759529613380 : Int) * 274877906944 = (-189882403345 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P04AtanValue.hi))) = q11EdgeS001G008082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082P04.l.lo = N3.frac (1107941295355) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1107941295355 : Int) * 2199023255552 = (1107941295355 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.lo) = q11EdgeS001G008082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082P04.l.hi = N3.frac (1107941296925) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1107941296925 : Int) * 2199023255552 = (1107941296925 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P04LogValue.hi) = q11EdgeS001G008082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082P04.a.lo = N3.frac (1670544086681) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1670544086681 : Int) * 1099511627776 = (1670544086681 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G008082P04AtanValue.lo = q11EdgeS001G008082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082P04.a.hi = N3.frac (1670544086683) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1670544086683 : Int) * 1099511627776 = (1670544086683 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G008082P04AtanValue.hi = q11EdgeS001G008082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082P04_exact : edge (q11EdgeS001G008082X - pinnedEdge 4) q11EdgeS001G008082Y = q11EdgeS001G008082P04 := by
  rw [q11EdgeS001G008082P04U_exact]
  exact q11EdgeS001G008082P04AtU_exact

end Li2Lean.P0.Q11Data
end
