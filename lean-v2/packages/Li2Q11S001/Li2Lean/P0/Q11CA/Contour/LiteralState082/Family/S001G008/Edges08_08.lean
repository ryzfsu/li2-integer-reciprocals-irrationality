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
def q11EdgeS001G008082P08U : Rat := ((1443075823778793766799 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082P08LogArgument : Rat := ((2093816767721362245698618732358975194706401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082P08AtanArgument : Rat := ((1443075823778793766799 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082P08U_exact : q11EdgeS001G008082X - pinnedEdge 8 = q11EdgeS001G008082P08U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 32 - (40 : Int) * 1251731307114131005000) * (1251731307114131005000 : Int) = (1443075823778793766799 : Int) * 1251731307114131005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G008082X - pinnedEdge 8) = N3.frac (1443075823778793766799) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082P08U = N3.frac (1443075823778793766799) (1251731307114131005000) := rfl
  have hInt9 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1443075823778793766799 : Int) * 1251731307114131005000 = (1443075823778793766799 : Int) * 1251731307114131005000 := rfl
  have hBridge12 : (q11EdgeS001G008082X - pinnedEdge 8) = q11EdgeS001G008082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082P08LogArgument_exact : q11EdgeS001G008082P08U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082P08LogArgument := by
  have hBridge1 : q11EdgeS001G008082P08U = N3.frac (1443075823778793766799) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1443075823778793766799 : Int) * (1443075823778793766799 : Int) * (1566831265209650953128772956302310025000000 : Int) = (2082467833174844241547993732358975194706401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082P08U * q11EdgeS001G008082P08U) = N3.frac (2082467833174844241547993732358975194706401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08U ^ 2) = (q11EdgeS001G008082P08U * q11EdgeS001G008082P08U) := pow_two q11EdgeS001G008082P08U
  have hBridge8 : (q11EdgeS001G008082P08U ^ 2) = N3.frac (2082467833174844241547993732358975194706401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2082467833174844241547993732358975194706401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (2093816767721362245698618732358975194706401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082P08U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (2093816767721362245698618732358975194706401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082P08LogArgument = N3.frac (2093816767721362245698618732358975194706401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2093816767721362245698618732358975194706401 : Int) * 1566831265209650953128772956302310025000000 = (2093816767721362245698618732358975194706401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082P08U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082P08AtanArgument_exact : q11EdgeS001G008082P08U / q11EdgeS001G008082Y = q11EdgeS001G008082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G008082P08U = N3.frac (1443075823778793766799) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1443075823778793766799 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (1443075823778793766799 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082P08U / q11EdgeS001G008082Y) = N3.frac (1443075823778793766799) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082P08AtanArgument = N3.frac (1443075823778793766799) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1443075823778793766799 : Int) * 106531378225000000000 = (1443075823778793766799 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082P08U / q11EdgeS001G008082Y) = q11EdgeS001G008082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082P08LogK : Int := 1
def q11EdgeS001G008082P08LogDown : Rat := ((734659798301 : Rat) / 1099511627776)
def q11EdgeS001G008082P08LogUp : Rat := ((367329899151 : Rat) / 549755813888)
def q11EdgeS001G008082P08LogY : Rat := ((-364851829475 : Rat) / 1834171426077)
theorem q11EdgeS001G008082P08LogK_exact : logRed q11EdgeS001G008082P08LogArgument = q11EdgeS001G008082P08LogK := by
  have hBridge1 : q11EdgeS001G008082P08LogArgument = N3.frac (2093816767721362245698618732358975194706401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (688243097311959583203755446847107787253601 : Int) * 2093816767721362245698618732358975194706401 + (-919725671434980477983082979915335395734693 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082P08LogArgument.num = (2093816767721362245698618732358975194706401 : Int) ∧ q11EdgeS001G008082P08LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (688243097311959583203755446847107787253601) (-919725671434980477983082979915335395734693) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2093816767721362245698618732358975194706401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2093816767721362245698618732358975194706401 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2093816767721362245698618732358975194706401 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1566831265209650953128772956302310025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1566831265209650953128772956302310025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1566831265209650953128772956302310025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2093816767721362245698618732358975194706401 : Int) * 1 * (1566831265209650953128772956302310025000000 : Int) = (2093816767721362245698618732358975194706401 : Int) * 1566831265209650953128772956302310025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082P08LogArgument / pow2z (0 : Int)) = N3.frac (2093816767721362245698618732358975194706401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt41 : (4 : Int) * 1566831265209650953128772956302310025000000 < (2093816767721362245698618732358975194706401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14125242325482924580764371867685484119202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G008082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G008082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2093816767721362245698618732358975194706401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G008082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G008082P08LogDown_exact : rdn (q11EdgeS001G008082P08LogArgument / pow2z q11EdgeS001G008082P08LogK) = q11EdgeS001G008082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P08LogArgument = N3.frac (2093816767721362245698618732358975194706401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3133662530419301906257545912604620050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2093816767721362245698618732358975194706401 : Int) * 1 * (3133662530419301906257545912604620050000000 : Int) = (2093816767721362245698618732358975194706401 : Int) * 1566831265209650953128772956302310025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P08LogArgument / pow2z q11EdgeS001G008082P08LogK) = N3.frac (2093816767721362245698618732358975194706401) (3133662530419301906257545912604620050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3133662530419301906257545912604620050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734659798301 : Int) * 3133662530419301906257545912604620050000000 ≤ (2093816767721362245698618732358975194706401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 752281767845646817465361201100966866594176 rfl
  have hInt18 : (2093816767721362245698618732358975194706401 : Int) * 1099511627776 < ((734659798301 : Int)+1) * 3133662530419301906257545912604620050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2381380762573655088792184711503653183405823 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082P08LogArgument / pow2z q11EdgeS001G008082P08LogK)) = N3.frac (734659798301) 1099511627776 := root129_rdn_cert (734659798301 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P08LogDown = N3.frac (734659798301) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734659798301 : Int) * 1099511627776 = (734659798301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082P08LogArgument / pow2z q11EdgeS001G008082P08LogK)) = q11EdgeS001G008082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P08LogUp_exact : rup (q11EdgeS001G008082P08LogArgument / pow2z q11EdgeS001G008082P08LogK) = q11EdgeS001G008082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P08LogArgument = N3.frac (2093816767721362245698618732358975194706401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3133662530419301906257545912604620050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2093816767721362245698618732358975194706401 : Int) * 1 * (3133662530419301906257545912604620050000000 : Int) = (2093816767721362245698618732358975194706401 : Int) * 1566831265209650953128772956302310025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P08LogArgument / pow2z q11EdgeS001G008082P08LogK) = N3.frac (2093816767721362245698618732358975194706401) (3133662530419301906257545912604620050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3133662530419301906257545912604620050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734659798302 : Int)-1) * 3133662530419301906257545912604620050000000 < (2093816767721362245698618732358975194706401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752281767845646817465361201100966866594175 rfl
  have hInt18 : (2093816767721362245698618732358975194706401 : Int) * 1099511627776 ≤ (734659798302 : Int) * 3133662530419301906257545912604620050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381380762573655088792184711503653183405824 rfl
  have hBridge19 : (rup (q11EdgeS001G008082P08LogArgument / pow2z q11EdgeS001G008082P08LogK)) = N3.frac (734659798302) 1099511627776 := root129_rup_cert (734659798302 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P08LogUp = N3.frac (367329899151) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734659798302 : Int) * 549755813888 = (367329899151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082P08LogArgument / pow2z q11EdgeS001G008082P08LogK)) = q11EdgeS001G008082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P08LogY_exact : logCoordinate q11EdgeS001G008082P08LogDown = q11EdgeS001G008082P08LogY := by
  have hBridge1 : q11EdgeS001G008082P08LogDown = N3.frac (734659798301) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734659798301 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364851829475 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082P08LogDown - (1 : Rat)) = N3.frac (-364851829475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734659798301 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834171426077 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082P08LogDown + (1 : Rat)) = N3.frac (1834171426077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364851829475 : Int) * 1099511627776 * (1834171426077 : Int) = (-364851829475 : Int) * 1099511627776 * (1834171426077 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082P08LogDown - (1 : Rat)) / (q11EdgeS001G008082P08LogDown + (1 : Rat))) = N3.frac (-364851829475) (1834171426077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082P08LogDown = ((q11EdgeS001G008082P08LogDown - (1 : Rat)) / (q11EdgeS001G008082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082P08LogDown = N3.frac (-364851829475) (1834171426077) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt23 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364851829475 : Int) * 1834171426077 = (-364851829475 : Int) * 1834171426077 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082P08LogDown = q11EdgeS001G008082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082P08LogH0 : Rat := ((1601398836162921460753839145161616072954230983732016543709659972755656731081686359530039427487391168730390398377436462712588 : Rat) / 1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713)
def q11EdgeS001G008082P08LogH1 : Rat := ((160381174505290621501598154282438732878658701582906310732878979518481949322180935666995490553112499 : Rat) / 469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497)
def q11EdgeS001G008082P08LogH2 : Rat := ((143679390420469553105421599990607556598920086581168249527454269351730790368 : Rat) / 698041069754667646104858793534512259043028779840441904253100544308410654965)
def q11EdgeS001G008082P08LogH3 : Rat := ((42816869069954018835228487212602173256400241514317 : Rat) / 290488647287693108099820104489515353406895926882719)
def q11EdgeS001G008082P08LogH4 : Rat := ((1414966101475999442247772 : Rat) / 12335344340870231543903073)
def q11EdgeS001G008082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P08LogP1 : Rat := ((133116857471254478775625 : Rat) / 3364184820237335875609929)
def q11EdgeS001G008082P08LogP2 : Rat := ((17720097743022279345649600187335993599094140625 : Rat) / 11317739504715315899992991084007091691177763385041)
def q11EdgeS001G008082P08LogP3 : Rat := ((2358843725634594933209984607580717995544727066570946173390361572265625 : Rat) / 38074967441163689787537752374609759584165206173115012959260029689549672089)
def q11EdgeS001G008082P08LogP4 : Rat := ((314001864022263278414122490666172409074734483135185196821643386509840827845820581207275390625 : Rat) / 128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681)
def q11EdgeS001G008082P08LogP5 : Rat := ((41798941378759850413390287800376624803047640223941796140885994030265042069748149207491100109853027935123443603515625 : Rat) / 430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649)
def q11EdgeS001G008082P08LogP6 : Rat := ((5564143721965696177641043327132512974572042388007096168938792912080144483316016126019783003686730111631648578507525223507940769195556640625 : Rat) / 1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921)
theorem q11EdgeS001G008082P08LogH6_exact : hsum (q11EdgeS001G008082P08LogY ^ 2) 6 0 = q11EdgeS001G008082P08LogH6 := by
  have hBridge1 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt2 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge6 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge8 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082P08LogH5_exact : hsum (q11EdgeS001G008082P08LogY ^ 2) 5 1 = q11EdgeS001G008082P08LogH5 := by
  have hBridge1 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt2 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge6 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge8 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133116857471254478775625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3364184820237335875609929 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH6)) = q11EdgeS001G008082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 5 0 q11EdgeS001G008082P08LogH6 q11EdgeS001G008082P08LogH5 q11EdgeS001G008082P08LogH6_exact hBridge32
theorem q11EdgeS001G008082P08LogH4_exact : hsum (q11EdgeS001G008082P08LogY ^ 2) 4 2 = q11EdgeS001G008082P08LogH4 := by
  have hBridge1 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt2 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge6 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge8 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P08LogH4 = N3.frac (1414966101475999442247772) (12335344340870231543903073) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37006033022610694631709219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133116857471254478775625 : Int) * (1 : Int) * (37006033022610694631709219 : Int) = (133116857471254478775625 : Int) * 3364184820237335875609929 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH5) = N3.frac (133116857471254478775625) (37006033022610694631709219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37006033022610694631709219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12335344340870231543903073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37006033022610694631709219 + (133116857471254478775625 : Int) * 9) * (12335344340870231543903073 : Int) = (1414966101475999442247772 : Int) * 9 * 37006033022610694631709219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH5)) = N3.frac (1414966101475999442247772) (12335344340870231543903073) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12335344340870231543903073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12335344340870231543903073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1414966101475999442247772 : Int) * 12335344340870231543903073 = (1414966101475999442247772 : Int) * 12335344340870231543903073 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH5)) = q11EdgeS001G008082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 4 1 q11EdgeS001G008082P08LogH5 q11EdgeS001G008082P08LogH4 q11EdgeS001G008082P08LogH5_exact hBridge32
theorem q11EdgeS001G008082P08LogH3_exact : hsum (q11EdgeS001G008082P08LogY ^ 2) 3 3 = q11EdgeS001G008082P08LogH3 := by
  have hBridge1 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt2 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge6 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge8 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P08LogH3 = N3.frac (42816869069954018835228487212602173256400241514317) (290488647287693108099820104489515353406895926882719) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P08LogH4 = N3.frac (1414966101475999442247772) (12335344340870231543903073) := rfl
  have hInt19 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12335344340870231543903073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41498378183956158299974300641359336200985132411817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133116857471254478775625 : Int) * (1414966101475999442247772 : Int) * (41498378183956158299974300641359336200985132411817 : Int) = (188355840856837219322026653034691007916444157500 : Int) * 3364184820237335875609929 * 12335344340870231543903073 := rfl
  have hBridge23 : ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH4) = N3.frac (188355840856837219322026653034691007916444157500) (41498378183956158299974300641359336200985132411817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41498378183956158299974300641359336200985132411817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (290488647287693108099820104489515353406895926882719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41498378183956158299974300641359336200985132411817 + (188355840856837219322026653034691007916444157500 : Int) * 7) * (290488647287693108099820104489515353406895926882719 : Int) = (42816869069954018835228487212602173256400241514317 : Int) * 7 * 41498378183956158299974300641359336200985132411817 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH4)) = N3.frac (42816869069954018835228487212602173256400241514317) (290488647287693108099820104489515353406895926882719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290488647287693108099820104489515353406895926882719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290488647287693108099820104489515353406895926882719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42816869069954018835228487212602173256400241514317 : Int) * 290488647287693108099820104489515353406895926882719 = (42816869069954018835228487212602173256400241514317 : Int) * 290488647287693108099820104489515353406895926882719 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH4)) = q11EdgeS001G008082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 3 2 q11EdgeS001G008082P08LogH4 q11EdgeS001G008082P08LogH3 q11EdgeS001G008082P08LogH4_exact hBridge32
theorem q11EdgeS001G008082P08LogH2_exact : hsum (q11EdgeS001G008082P08LogY ^ 2) 2 4 = q11EdgeS001G008082P08LogH2 := by
  have hBridge1 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt2 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge6 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge8 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P08LogH2 = N3.frac (143679390420469553105421599990607556598920086581168249527454269351730790368) (698041069754667646104858793534512259043028779840441904253100544308410654965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P08LogH3 = N3.frac (42816869069954018835228487212602173256400241514317) (290488647287693108099820104489515353406895926882719) := rfl
  have hInt19 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (290488647287693108099820104489515353406895926882719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139608213950933529220971758706902451808605755968088380850620108861682130993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133116857471254478775625 : Int) * (42816869069954018835228487212602173256400241514317 : Int) * (139608213950933529220971758706902451808605755968088380850620108861682130993 : Int) = (814235293907204776889968256741020958062866122615973735366832098009731875 : Int) * 3364184820237335875609929 * 290488647287693108099820104489515353406895926882719 := rfl
  have hBridge23 : ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH3) = N3.frac (814235293907204776889968256741020958062866122615973735366832098009731875) (139608213950933529220971758706902451808605755968088380850620108861682130993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139608213950933529220971758706902451808605755968088380850620108861682130993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (698041069754667646104858793534512259043028779840441904253100544308410654965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139608213950933529220971758706902451808605755968088380850620108861682130993 + (814235293907204776889968256741020958062866122615973735366832098009731875 : Int) * 5) * (698041069754667646104858793534512259043028779840441904253100544308410654965 : Int) = (143679390420469553105421599990607556598920086581168249527454269351730790368 : Int) * 5 * 139608213950933529220971758706902451808605755968088380850620108861682130993 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH3)) = N3.frac (143679390420469553105421599990607556598920086581168249527454269351730790368) (698041069754667646104858793534512259043028779840441904253100544308410654965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (698041069754667646104858793534512259043028779840441904253100544308410654965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (698041069754667646104858793534512259043028779840441904253100544308410654965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143679390420469553105421599990607556598920086581168249527454269351730790368 : Int) * 698041069754667646104858793534512259043028779840441904253100544308410654965 = (143679390420469553105421599990607556598920086581168249527454269351730790368 : Int) * 698041069754667646104858793534512259043028779840441904253100544308410654965 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH3)) = q11EdgeS001G008082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 2 3 q11EdgeS001G008082P08LogH3 q11EdgeS001G008082P08LogH2 q11EdgeS001G008082P08LogH3_exact hBridge32
theorem q11EdgeS001G008082P08LogH1_exact : hsum (q11EdgeS001G008082P08LogY ^ 2) 1 5 = q11EdgeS001G008082P08LogH1 := by
  have hBridge1 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt2 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge6 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge8 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P08LogH1 = N3.frac (160381174505290621501598154282438732878658701582906310732878979518481949322180935666995490553112499) (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P08LogH2 = N3.frac (143679390420469553105421599990607556598920086581168249527454269351730790368) (698041069754667646104858793534512259043028779840441904253100544308410654965) := rfl
  have hInt19 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (698041069754667646104858793534512259043028779840441904253100544308410654965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133116857471254478775625 : Int) * (143679390420469553105421599990607556598920086581168249527454269351730790368 : Int) * (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 : Int) = (3825229787231674323397244001825267931157809800089503923569417552617332447173408610667092436636000 : Int) * 3364184820237335875609929 * 698041069754667646104858793534512259043028779840441904253100544308410654965 := rfl
  have hBridge23 : ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH2) = N3.frac (3825229787231674323397244001825267931157809800089503923569417552617332447173408610667092436636000) (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 + (3825229787231674323397244001825267931157809800089503923569417552617332447173408610667092436636000 : Int) * 3) * (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 : Int) = (160381174505290621501598154282438732878658701582906310732878979518481949322180935666995490553112499 : Int) * 3 * 469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH2)) = N3.frac (160381174505290621501598154282438732878658701582906310732878979518481949322180935666995490553112499) (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160381174505290621501598154282438732878658701582906310732878979518481949322180935666995490553112499 : Int) * 469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 = (160381174505290621501598154282438732878658701582906310732878979518481949322180935666995490553112499 : Int) * 469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH2)) = q11EdgeS001G008082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 1 4 q11EdgeS001G008082P08LogH2 q11EdgeS001G008082P08LogH1 q11EdgeS001G008082P08LogH2_exact hBridge32
theorem q11EdgeS001G008082P08LogH0_exact : hsum (q11EdgeS001G008082P08LogY ^ 2) 0 6 = q11EdgeS001G008082P08LogH0 := by
  have hBridge1 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt2 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge6 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge8 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P08LogH0 = N3.frac (1601398836162921460753839145161616072954230983732016543709659972755656731081686359530039427487391168730390398377436462712588) (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P08LogH1 = N3.frac (160381174505290621501598154282438732878658701582906310732878979518481949322180935666995490553112499) (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497) := rfl
  have hInt19 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133116857471254478775625 : Int) * (160381174505290621501598154282438732878658701582906310732878979518481949322180935666995490553112499 : Int) * (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 : Int) = (21349437947693164202782655324776587080180806775447698953846158917438078697346167410579030937921657389969982351778404036875 : Int) * 3364184820237335875609929 * 469667834154176841534602730841840394842502675348450420427928685897593850625022581168985194349429497 := rfl
  have hBridge23 : ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH1) = N3.frac (21349437947693164202782655324776587080180806775447698953846158917438078697346167410579030937921657389969982351778404036875) (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 + (21349437947693164202782655324776587080180806775447698953846158917438078697346167410579030937921657389969982351778404036875 : Int) * 1) * (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 : Int) = (1601398836162921460753839145161616072954230983732016543709659972755656731081686359530039427487391168730390398377436462712588 : Int) * 1 * 1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH1)) = N3.frac (1601398836162921460753839145161616072954230983732016543709659972755656731081686359530039427487391168730390398377436462712588) (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1601398836162921460753839145161616072954230983732016543709659972755656731081686359530039427487391168730390398377436462712588 : Int) * 1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 = (1601398836162921460753839145161616072954230983732016543709659972755656731081686359530039427487391168730390398377436462712588 : Int) * 1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P08LogY ^ 2) * q11EdgeS001G008082P08LogH1)) = q11EdgeS001G008082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 0 5 q11EdgeS001G008082P08LogH1 q11EdgeS001G008082P08LogH0 q11EdgeS001G008082P08LogH1_exact hBridge32
theorem q11EdgeS001G008082P08LogP0_exact : (q11EdgeS001G008082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P08LogP0 := by
  have hBridge1 : q11EdgeS001G008082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082P08LogP1_exact : (q11EdgeS001G008082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P08LogP1 := by
  have hBridge1 : q11EdgeS001G008082P08LogP1 = N3.frac (133116857471254478775625) (3364184820237335875609929) := rfl
  have hBridge2 : q11EdgeS001G008082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt4 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge8 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge10 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133116857471254478775625 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1 * 3364184820237335875609929 := rfl
  have hBridge15 : (q11EdgeS001G008082P08LogP0 * (q11EdgeS001G008082P08LogY ^ 2)) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133116857471254478775625 : Int) * 3364184820237335875609929 = (133116857471254478775625 : Int) * 3364184820237335875609929 := rfl
  have hBridge19 : (q11EdgeS001G008082P08LogP0 * (q11EdgeS001G008082P08LogY ^ 2)) = q11EdgeS001G008082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 0 q11EdgeS001G008082P08LogP0 q11EdgeS001G008082P08LogP1 q11EdgeS001G008082P08LogP0_exact hBridge19
theorem q11EdgeS001G008082P08LogP2_exact : (q11EdgeS001G008082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P08LogP2 := by
  have hBridge1 : q11EdgeS001G008082P08LogP2 = N3.frac (17720097743022279345649600187335993599094140625) (11317739504715315899992991084007091691177763385041) := rfl
  have hBridge2 : q11EdgeS001G008082P08LogP1 = N3.frac (133116857471254478775625) (3364184820237335875609929) := rfl
  have hBridge3 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt4 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge8 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge10 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge9.trans hBridge8
  have hInt11 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11317739504715315899992991084007091691177763385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133116857471254478775625 : Int) * (133116857471254478775625 : Int) * (11317739504715315899992991084007091691177763385041 : Int) = (17720097743022279345649600187335993599094140625 : Int) * 3364184820237335875609929 * 3364184820237335875609929 := rfl
  have hBridge15 : (q11EdgeS001G008082P08LogP1 * (q11EdgeS001G008082P08LogY ^ 2)) = N3.frac (17720097743022279345649600187335993599094140625) (11317739504715315899992991084007091691177763385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11317739504715315899992991084007091691177763385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11317739504715315899992991084007091691177763385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17720097743022279345649600187335993599094140625 : Int) * 11317739504715315899992991084007091691177763385041 = (17720097743022279345649600187335993599094140625 : Int) * 11317739504715315899992991084007091691177763385041 := rfl
  have hBridge19 : (q11EdgeS001G008082P08LogP1 * (q11EdgeS001G008082P08LogY ^ 2)) = q11EdgeS001G008082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 1 q11EdgeS001G008082P08LogP1 q11EdgeS001G008082P08LogP2 q11EdgeS001G008082P08LogP1_exact hBridge19
theorem q11EdgeS001G008082P08LogP3_exact : (q11EdgeS001G008082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P08LogP3 := by
  have hBridge1 : q11EdgeS001G008082P08LogP3 = N3.frac (2358843725634594933209984607580717995544727066570946173390361572265625) (38074967441163689787537752374609759584165206173115012959260029689549672089) := rfl
  have hBridge2 : q11EdgeS001G008082P08LogP2 = N3.frac (17720097743022279345649600187335993599094140625) (11317739504715315899992991084007091691177763385041) := rfl
  have hBridge3 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt4 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge8 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge10 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge9.trans hBridge8
  have hInt11 : (11317739504715315899992991084007091691177763385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38074967441163689787537752374609759584165206173115012959260029689549672089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17720097743022279345649600187335993599094140625 : Int) * (133116857471254478775625 : Int) * (38074967441163689787537752374609759584165206173115012959260029689549672089 : Int) = (2358843725634594933209984607580717995544727066570946173390361572265625 : Int) * 11317739504715315899992991084007091691177763385041 * 3364184820237335875609929 := rfl
  have hBridge15 : (q11EdgeS001G008082P08LogP2 * (q11EdgeS001G008082P08LogY ^ 2)) = N3.frac (2358843725634594933209984607580717995544727066570946173390361572265625) (38074967441163689787537752374609759584165206173115012959260029689549672089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38074967441163689787537752374609759584165206173115012959260029689549672089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38074967441163689787537752374609759584165206173115012959260029689549672089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2358843725634594933209984607580717995544727066570946173390361572265625 : Int) * 38074967441163689787537752374609759584165206173115012959260029689549672089 = (2358843725634594933209984607580717995544727066570946173390361572265625 : Int) * 38074967441163689787537752374609759584165206173115012959260029689549672089 := rfl
  have hBridge19 : (q11EdgeS001G008082P08LogP2 * (q11EdgeS001G008082P08LogY ^ 2)) = q11EdgeS001G008082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 2 q11EdgeS001G008082P08LogP2 q11EdgeS001G008082P08LogP3 q11EdgeS001G008082P08LogP2_exact hBridge19
theorem q11EdgeS001G008082P08LogP4_exact : (q11EdgeS001G008082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P08LogP4 := by
  have hBridge1 : q11EdgeS001G008082P08LogP4 = N3.frac (314001864022263278414122490666172409074734483135185196821643386509840827845820581207275390625) (128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681) := rfl
  have hBridge2 : q11EdgeS001G008082P08LogP3 = N3.frac (2358843725634594933209984607580717995544727066570946173390361572265625) (38074967441163689787537752374609759584165206173115012959260029689549672089) := rfl
  have hBridge3 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt4 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge8 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge10 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge9.trans hBridge8
  have hInt11 : (38074967441163689787537752374609759584165206173115012959260029689549672089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2358843725634594933209984607580717995544727066570946173390361572265625 : Int) * (133116857471254478775625 : Int) * (128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681 : Int) = (314001864022263278414122490666172409074734483135185196821643386509840827845820581207275390625 : Int) * 38074967441163689787537752374609759584165206173115012959260029689549672089 * 3364184820237335875609929 := rfl
  have hBridge15 : (q11EdgeS001G008082P08LogP3 * (q11EdgeS001G008082P08LogY ^ 2)) = N3.frac (314001864022263278414122490666172409074734483135185196821643386509840827845820581207275390625) (128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314001864022263278414122490666172409074734483135185196821643386509840827845820581207275390625 : Int) * 128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681 = (314001864022263278414122490666172409074734483135185196821643386509840827845820581207275390625 : Int) * 128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681 := rfl
  have hBridge19 : (q11EdgeS001G008082P08LogP3 * (q11EdgeS001G008082P08LogY ^ 2)) = q11EdgeS001G008082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 3 q11EdgeS001G008082P08LogP3 q11EdgeS001G008082P08LogP4 q11EdgeS001G008082P08LogP3_exact hBridge19
theorem q11EdgeS001G008082P08LogP5_exact : (q11EdgeS001G008082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P08LogP5 := by
  have hBridge1 : q11EdgeS001G008082P08LogP5 = N3.frac (41798941378759850413390287800376624803047640223941796140885994030265042069748149207491100109853027935123443603515625) (430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649) := rfl
  have hBridge2 : q11EdgeS001G008082P08LogP4 = N3.frac (314001864022263278414122490666172409074734483135185196821643386509840827845820581207275390625) (128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681) := rfl
  have hBridge3 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt4 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge8 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge10 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge9.trans hBridge8
  have hInt11 : (128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314001864022263278414122490666172409074734483135185196821643386509840827845820581207275390625 : Int) * (133116857471254478775625 : Int) * (430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649 : Int) = (41798941378759850413390287800376624803047640223941796140885994030265042069748149207491100109853027935123443603515625 : Int) * 128091227496593684054891653865956471320682547822304660116707823426616504715915249409723234822571681 * 3364184820237335875609929 := rfl
  have hBridge15 : (q11EdgeS001G008082P08LogP4 * (q11EdgeS001G008082P08LogY ^ 2)) = N3.frac (41798941378759850413390287800376624803047640223941796140885994030265042069748149207491100109853027935123443603515625) (430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41798941378759850413390287800376624803047640223941796140885994030265042069748149207491100109853027935123443603515625 : Int) * 430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649 = (41798941378759850413390287800376624803047640223941796140885994030265042069748149207491100109853027935123443603515625 : Int) * 430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649 := rfl
  have hBridge19 : (q11EdgeS001G008082P08LogP4 * (q11EdgeS001G008082P08LogY ^ 2)) = q11EdgeS001G008082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 4 q11EdgeS001G008082P08LogP4 q11EdgeS001G008082P08LogP5 q11EdgeS001G008082P08LogP4_exact hBridge19
theorem q11EdgeS001G008082P08LogP6_exact : (q11EdgeS001G008082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P08LogP6 := by
  have hBridge1 : q11EdgeS001G008082P08LogP6 = N3.frac (5564143721965696177641043327132512974572042388007096168938792912080144483316016126019783003686730111631648578507525223507940769195556640625) (1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921) := rfl
  have hBridge2 : q11EdgeS001G008082P08LogP5 = N3.frac (41798941378759850413390287800376624803047640223941796140885994030265042069748149207491100109853027935123443603515625) (430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649) := rfl
  have hBridge3 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hInt4 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge8 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge10 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge9.trans hBridge8
  have hInt11 : (430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41798941378759850413390287800376624803047640223941796140885994030265042069748149207491100109853027935123443603515625 : Int) * (133116857471254478775625 : Int) * (1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921 : Int) = (5564143721965696177641043327132512974572042388007096168938792912080144483316016126019783003686730111631648578507525223507940769195556640625 : Int) * 430922563149607717241197224500956223420195502806336957660676494683150541559365506941671017240764412183751022552452197820649 * 3364184820237335875609929 := rfl
  have hBridge15 : (q11EdgeS001G008082P08LogP5 * (q11EdgeS001G008082P08LogY ^ 2)) = N3.frac (5564143721965696177641043327132512974572042388007096168938792912080144483316016126019783003686730111631648578507525223507940769195556640625) (1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5564143721965696177641043327132512974572042388007096168938792912080144483316016126019783003686730111631648578507525223507940769195556640625 : Int) * 1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921 = (5564143721965696177641043327132512974572042388007096168938792912080144483316016126019783003686730111631648578507525223507940769195556640625 : Int) * 1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921 := rfl
  have hBridge19 : (q11EdgeS001G008082P08LogP5 * (q11EdgeS001G008082P08LogY ^ 2)) = q11EdgeS001G008082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08LogY ^ 2) 5 q11EdgeS001G008082P08LogP5 q11EdgeS001G008082P08LogP6 q11EdgeS001G008082P08LogP5_exact hBridge19
def q11EdgeS001G008082P08LogPositive : QI := ⟨((318785063487 : Rat) / 1099511627776), ((159392533493 : Rat) / 549755813888)⟩
theorem q11EdgeS001G008082P08LogPositive_exact : logPos q11EdgeS001G008082P08LogArgument q11EdgeS001G008082P08LogK = q11EdgeS001G008082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082P08LogArgument q11EdgeS001G008082P08LogK q11EdgeS001G008082P08LogDown q11EdgeS001G008082P08LogUp q11EdgeS001G008082P08LogY q11EdgeS001G008082P08LogH0 q11EdgeS001G008082P08LogP6 q11EdgeS001G008082P08LogPositive
    q11EdgeS001G008082P08LogDown_exact q11EdgeS001G008082P08LogUp_exact q11EdgeS001G008082P08LogY_exact q11EdgeS001G008082P08LogH0_exact q11EdgeS001G008082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P08LogDown = N3.frac (734659798301) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P08LogUp = N3.frac (367329899151) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G008082P08LogY = N3.frac (-364851829475) (1834171426077) := rfl
  have hBridge7 : q11EdgeS001G008082P08LogH0 = N3.frac (1601398836162921460753839145161616072954230983732016543709659972755656731081686359530039427487391168730390398377436462712588) (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713) := rfl
  have hBridge8 : q11EdgeS001G008082P08LogP6 = N3.frac (5564143721965696177641043327132512974572042388007096168938792912080144483316016126019783003686730111631648578507525223507940769195556640625) (1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734659798301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734659798300 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834171426077 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834171426076 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364851829475 : Int) * 1 < (0 : Int) * 1834171426077 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364851829474 rfl
  have hBridge16 : q11EdgeS001G008082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G008082P08LogY) = N3.frac (364851829475) (1834171426077) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364851829475) (1834171426077))
  have hInt18 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364851829475 : Int) * (1601398836162921460753839145161616072954230983732016543709659972755656731081686359530039427487391168730390398377436462712588 : Int) * (2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901 : Int) = (-584273295093177684116777624742085718764916242356355199103435744290080015490251363942687486337656270406241349878981764981260352911931300 : Int) * 1834171426077 * 1580049398215228296551056489836839485874050176956568844755813813838218652384340192119460396549469511340420416025658058675713 := rfl
  have hBridge22 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogH0) = N3.frac (-584273295093177684116777624742085718764916242356355199103435744290080015490251363942687486337656270406241349878981764981260352911931300) (2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-584273295093177684116777624742085718764916242356355199103435744290080015490251363942687486337656270406241349878981764981260352911931300 : Int) * (2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901 : Int) = (-1168546590186355368233555249484171437529832484712710398206871488580160030980502727885374972675312540812482699757963529962520705823862600 : Int) * 1 * 2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogH0)) = N3.frac (-1168546590186355368233555249484171437529832484712710398206871488580160030980502727885374972675312540812482699757963529962520705823862600) (2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2659004086037240648838752748561144119293396975685519842905969048802174253209014258002472863301462751443674111329389912954796419181797875075297045139772054387917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364851829475 : Int) * (5564143721965696177641043327132512974572042388007096168938792912080144483316016126019783003686730111631648578507525223507940769195556640625 : Int) * (2659004086037240648838752748561144119293396975685519842905969048802174253209014258002472863301462751443674111329389912954796419181797875075297045139772054387917 : Int) = (2030088016421019993604349247752038264526783820451636836519582263270603542560177098146919978937614151009377961178753742851580466830937564373016357421875 : Int) * 1834171426077 * 1449703145645675055142875052789718217008462257538117513491093934566266664895373702548089465332920229787201610039570744562318501548011440047425623921 := rfl
  have hBridge32 : ((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) = N3.frac (2030088016421019993604349247752038264526783820451636836519582263270603542560177098146919978937614151009377961178753742851580466830937564373016357421875) (2659004086037240648838752748561144119293396975685519842905969048802174253209014258002472863301462751443674111329389912954796419181797875075297045139772054387917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834171426077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364851829475 : Int) * (-364851829475 : Int) * (3364184820237335875609929 : Int) = (133116857471254478775625 : Int) * 1834171426077 * 1834171426077 := rfl
  have hBridge37 : (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) = N3.frac (133116857471254478775625) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G008082P08LogY ^ 2) = (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogY) := pow_two q11EdgeS001G008082P08LogY
  have hBridge39 : (q11EdgeS001G008082P08LogY ^ 2) = N3.frac (133116857471254478775625) (3364184820237335875609929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3364184820237335875609929 - (133116857471254478775625 : Int) * 1) * (3364184820237335875609929 : Int) = (3231067962766081396834304 : Int) * 1 * 3364184820237335875609929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2)) = N3.frac (3231067962766081396834304) (3364184820237335875609929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2659004086037240648838752748561144119293396975685519842905969048802174253209014258002472863301462751443674111329389912954796419181797875075297045139772054387917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3364184820237335875609929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2553790405205183489836598832584528075063055461432586944298524838571435603237536950925570636440739250523569461178868353072884247899372454182108905663431591329792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3231067962766081396834304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2030088016421019993604349247752038264526783820451636836519582263270603542560177098146919978937614151009377961178753742851580466830937564373016357421875 : Int) * 3364184820237335875609929 * (2553790405205183489836598832584528075063055461432586944298524838571435603237536950925570636440739250523569461178868353072884247899372454182108905663431591329792 : Int) = (2030088016421019993604349247752038264526783820451636836519582263270603542560177098146919978937614151009377961178753742851580466830937564373016357421875 : Int) * 2659004086037240648838752748561144119293396975685519842905969048802174253209014258002472863301462751443674111329389912954796419181797875075297045139772054387917 * (3231067962766081396834304 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) / ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2))) = N3.frac (2030088016421019993604349247752038264526783820451636836519582263270603542560177098146919978937614151009377961178753742851580466830937564373016357421875) (2553790405205183489836598832584528075063055461432586944298524838571435603237536950925570636440739250523569461178868353072884247899372454182108905663431591329792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2553790405205183489836598832584528075063055461432586944298524838571435603237536950925570636440739250523569461178868353072884247899372454182108905663431591329792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2030088016421019993604349247752038264526783820451636836519582263270603542560177098146919978937614151009377961178753742851580466830937564373016357421875 : Int) * (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) = (2030088016421019993604349247752038264526783820451636836519582263270603542560177098146919978937614151009377961178753742851580466830937564373016357421875 : Int) * 1 * 2553790405205183489836598832584528075063055461432586944298524838571435603237536950925570636440739250523569461178868353072884247899372454182108905663431591329792 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) / ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2)))) = N3.frac (2030088016421019993604349247752038264526783820451636836519582263270603542560177098146919978937614151009377961178753742851580466830937564373016357421875) (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G008082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G008082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G008082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G008082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367329899151 : Int) * 1099511627776 - (734659798301 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G008082P08LogUp - q11EdgeS001G008082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734659798301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734659798301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734659798301 : Int) = (1 : Int) * 1099511627776 * (734659798301 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G008082P08LogUp - q11EdgeS001G008082P08LogDown) / q11EdgeS001G008082P08LogDown) = N3.frac (1) (734659798301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1168546590186355368233555249484171437529832484712710398206871488580160030980502727885374972675312540812482699757963529962520705823862600 : Int) * 1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 - (2030088016421019993604349247752038264526783820451636836519582263270603542560177098146919978937614151009377961178753742851580466830937564373016357421875 : Int) * 2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901) * (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) = (-514861836196089595137667132012419672291785979192317870958305370673726775238381166501454511185359249013833533019204159942313948693228597310254209691906556871475 : Int) * 2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901 * 1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) / ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2))))) = N3.frac (-514861836196089595137667132012419672291785979192317870958305370673726775238381166501454511185359249013833533019204159942313948693228597310254209691906556871475) (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G008082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-514861836196089595137667132012419672291785979192317870958305370673726775238381166501454511185359249013833533019204159942313948693228597310254209691906556871475 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896) * (608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000 : Int) = (176532017401894098691045082607563164319910481378809607211597069568701815893525543162746746326440464293279167349453100163979426158599643399271730462743794860246000493939656241 : Int) * 1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) / ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2))))) + ((q11EdgeS001G008082P08LogK : Rat) * L2.lo)) = N3.frac (176532017401894098691045082607563164319910481378809607211597069568701815893525543162746746326440464293279167349453100163979426158599643399271730462743794860246000493939656241) (608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1168546590186355368233555249484171437529832484712710398206871488580160030980502727885374972675312540812482699757963529962520705823862600 : Int) * 1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 + (2030088016421019993604349247752038264526783820451636836519582263270603542560177098146919978937614151009377961178753742851580466830937564373016357421875 : Int) * 2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901) * (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) = (-514861832135913562295627144803721176787709450138750230055031697634562248697174081381100314891519291138605231000448237584806462990067663648379080945873842027725 : Int) * 2898081457996530943263174742605021736856150109876284081678599445764341702609126386482458832682864423693091238274506866103599855294767901 * 1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) / ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2))))) = N3.frac (-514861832135913562295627144803721176787709450138750230055031697634562248697174081381100314891519291138605231000448237584806462990067663648379080945873842027725) (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734659798301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-514861832135913562295627144803721176787709450138750230055031697634562248697174081381100314891519291138605231000448237584806462990067663648379080945873842027725 : Int) * 734659798301 + (1 : Int) * 1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896) * (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) = (-514861832134175485425822121653254751717309898901374283687722602526585175488950676231682402240896759578244842768624358918166197616682250436261712778351319399629 : Int) * 1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 * 734659798301 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) / ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2))))) + ((q11EdgeS001G008082P08LogUp - q11EdgeS001G008082P08LogDown) / q11EdgeS001G008082P08LogDown)) = N3.frac (-514861832134175485425822121653254751717309898901374283687722602526585175488950676231682402240896759578244842768624358918166197616682250436261712778351319399629) (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G008082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-514861832134175485425822121653254751717309898901374283687722602526585175488950676231682402240896759578244842768624358918166197616682250436261712778351319399629 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896) * (608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000 : Int) = (176532019338765679631826630898658665418254511619457805963101155051231405175360981265973325394663110010447725264568537981271418254134817316340659676031588829847180786465765839 : Int) * 1276895202602591744918299416292264037531527730716293472149262419285717801618768475462785318220369625261784730589434176536442123949686227091054452831715795664896 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) / ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2))))) + ((q11EdgeS001G008082P08LogUp - q11EdgeS001G008082P08LogDown) / q11EdgeS001G008082P08LogDown)) + ((q11EdgeS001G008082P08LogK : Rat) * L2.hi)) = N3.frac (176532019338765679631826630898658665418254511619457805963101155051231405175360981265973325394663110010447725264568537981271418254134817316340659676031588829847180786465765839) (608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318785063487 : Int) * 608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000 ≤ (176532017401894098691045082607563164319910481378809607211597069568701815893525543162746746326440464293279167349453100163979426158599643399271730462743794860246000493939656241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302666780340045842380538146069260723974810637727276772628232398052505870558261590471782206213948387977236937563630670513857597196464007806128260095735458885291456659787350016 rfl
  have hInt115 : (176532017401894098691045082607563164319910481378809607211597069568701815893525543162746746326440464293279167349453100163979426158599643399271730462743794860246000493939656241 : Int) * 1099511627776 < ((318785063487 : Int)+1) * 608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306204299392177546729216137975130926001694513409261481227121157286219124873051197281697426268756549605630079509730810454828565728152914138992767293655389114708543340212649983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) / ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2))))) + ((q11EdgeS001G008082P08LogK : Rat) * L2.lo))) = N3.frac (318785063487) 1099511627776 := root129_rdn_cert (318785063487 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318785066986 : Int)-1) * 608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000 < (176532019338765679631826630898658665418254511619457805963101155051231405175360981265973325394663110010447725264568537981271418254134817316340659676031588829847180786465765839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84454630295888359628018057697909654107061972745092743811854944548077229666879897849478329381432746123515084382796951301264062306187433868155888274859559851526067737344344063 rfl
  have hInt119 : (176532019338765679631826630898658665418254511619457805963101155051231405175360981265973325394663110010447725264568537981271418254134817316340659676031588829847180786465765839 : Int) * 1099511627776 ≤ (318785066986 : Int) * 608871079732223389109754284044391649976505151136538253855353555338724995431312787753479632482704937582867017073361480968686162924616921945121027389390848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524416449436335029481736226346481995869443178391445510043498610790647765764432889904001303101272191459351932690564529667422100618429488076965139114531288148473932262655655936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) / ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2))))) + ((q11EdgeS001G008082P08LogUp - q11EdgeS001G008082P08LogDown) / q11EdgeS001G008082P08LogDown)) + ((q11EdgeS001G008082P08LogK : Rat) * L2.hi))) = N3.frac (318785066986) 1099511627776 := root129_rup_cert (318785066986 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G008082P08LogPositive.lo = N3.frac (318785063487) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G008082P08LogPositive.hi = N3.frac (159392533493) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318785063487 : Int) * 1099511627776 = (318785063487 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) / ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2))))) + ((q11EdgeS001G008082P08LogK : Rat) * L2.lo))) = q11EdgeS001G008082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318785066986 : Int) * 549755813888 = (159392533493 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G008082P08LogY * q11EdgeS001G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P08LogY) * q11EdgeS001G008082P08LogP6) / ((1 : Rat) - (q11EdgeS001G008082P08LogY ^ 2))))) + ((q11EdgeS001G008082P08LogUp - q11EdgeS001G008082P08LogDown) / q11EdgeS001G008082P08LogDown)) + ((q11EdgeS001G008082P08LogK : Rat) * L2.hi))) = q11EdgeS001G008082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G008082P08LogValue : QI := ⟨((318785063487 : Rat) / 1099511627776), ((159392533493 : Rat) / 549755813888)⟩
theorem q11EdgeS001G008082P08LogValue_exact : logI q11EdgeS001G008082P08LogArgument = q11EdgeS001G008082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082P08LogArgument q11EdgeS001G008082P08LogK q11EdgeS001G008082P08LogPositive q11EdgeS001G008082P08LogValue q11EdgeS001G008082P08LogK_exact q11EdgeS001G008082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P08LogArgument = N3.frac (2093816767721362245698618732358975194706401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (2093816767721362245698618732358975194706401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2093816767721362245698618732358975194706400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P08LogPositive.lo = N3.frac (318785063487) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G008082P08LogPositive.hi = N3.frac (159392533493) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G008082P08LogValue.lo = N3.frac (318785063487) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G008082P08LogValue.hi = N3.frac (159392533493) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318785063487 : Int) * 1099511627776 = (318785063487 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G008082P08LogPositive.lo = q11EdgeS001G008082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159392533493 : Int) * 549755813888 = (159392533493 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G008082P08LogPositive.hi = q11EdgeS001G008082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082P08AtanMagnitude : Rat := ((1443075823778793766799 : Rat) / 106531378225000000000)
def q11EdgeS001G008082P08AtanReduced : Rat := ((106531378225000000000 : Rat) / 1443075823778793766799)
def q11EdgeS001G008082P08AtanRatio : Rat := ((106531378225000000000 : Rat) / 1443075823778793766799)
def q11EdgeS001G008082P08AtanDown : Rat := ((5073039439 : Rat) / 68719476736)
def q11EdgeS001G008082P08AtanUp : Rat := ((81168631025 : Rat) / 1099511627776)
def q11EdgeS001G008082P08AtanIndex : Nat := 0
theorem q11EdgeS001G008082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082P08AtanArgument = q11EdgeS001G008082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082P08AtanArgument = N3.frac (1443075823778793766799) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (1443075823778793766799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443075823778793766799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082P08AtanMagnitude = N3.frac (1443075823778793766799) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1443075823778793766799 : Int) * 106531378225000000000 = (1443075823778793766799 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082P08AtanArgument = q11EdgeS001G008082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082P08AtanMagnitude = q11EdgeS001G008082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G008082P08AtanMagnitude = N3.frac (1443075823778793766799) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (1443075823778793766799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1336544445553793766798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1443075823778793766799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1443075823778793766799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (1443075823778793766799 : Int) = (106531378225000000000 : Int) * 1 * (1443075823778793766799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082P08AtanMagnitude) = N3.frac (106531378225000000000) (1443075823778793766799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082P08AtanReduced = N3.frac (106531378225000000000) (1443075823778793766799) := rfl
  have hInt14 : (1443075823778793766799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1443075823778793766799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 1443075823778793766799 = (106531378225000000000 : Int) * 1443075823778793766799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082P08AtanMagnitude) = q11EdgeS001G008082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082P08AtanIndex_exact : atIdx q11EdgeS001G008082P08AtanReduced = q11EdgeS001G008082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G008082P08AtanReduced = N3.frac (106531378225000000000) (1443075823778793766799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1443075823778793766799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1443075823778793766798 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106531378225000000000 : Int) * 8 < (1 : Int) * 1443075823778793766799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590824797978793766798 rfl
  have hBridge13 : q11EdgeS001G008082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082P08AtanIndex]
theorem q11EdgeS001G008082P08AtanRatio_exact : (q11EdgeS001G008082P08AtanReduced - (q11EdgeS001G008082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082P08AtanReduced * ((q11EdgeS001G008082P08AtanIndex : Rat) / 4)) = q11EdgeS001G008082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G008082P08AtanReduced = N3.frac (106531378225000000000) (1443075823778793766799) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1443075823778793766799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1443075823778793766799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 1 - (0 : Int) * 1443075823778793766799) * (1443075823778793766799 : Int) = (106531378225000000000 : Int) * 1443075823778793766799 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082P08AtanReduced - ((q11EdgeS001G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (106531378225000000000) (1443075823778793766799) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1443075823778793766799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1443075823778793766799 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082P08AtanReduced * ((q11EdgeS001G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082P08AtanReduced * ((q11EdgeS001G008082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1443075823778793766799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1443075823778793766799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106531378225000000000 : Int) * 1 * (1443075823778793766799 : Int) = (106531378225000000000 : Int) * 1443075823778793766799 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P08AtanReduced - ((q11EdgeS001G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P08AtanReduced * ((q11EdgeS001G008082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106531378225000000000) (1443075823778793766799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082P08AtanRatio = N3.frac (106531378225000000000) (1443075823778793766799) := rfl
  have hInt35 : (1443075823778793766799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1443075823778793766799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106531378225000000000 : Int) * 1443075823778793766799 = (106531378225000000000 : Int) * 1443075823778793766799 := rfl
  have hBridge38 : ((q11EdgeS001G008082P08AtanReduced - ((q11EdgeS001G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P08AtanReduced * ((q11EdgeS001G008082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082P08AtanDown_exact : rdn q11EdgeS001G008082P08AtanRatio = q11EdgeS001G008082P08AtanDown := by
  have hBridge1 : q11EdgeS001G008082P08AtanRatio = N3.frac (106531378225000000000) (1443075823778793766799) := rfl
  have hInt2 : 0 < (1443075823778793766799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81168631024 : Int) * 1443075823778793766799 ≤ (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1434714924500867427824 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 < ((81168631024 : Int)+1) * 1443075823778793766799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8360899277926338974 rfl
  have hBridge5 : (rdn q11EdgeS001G008082P08AtanRatio) = N3.frac (81168631024) 1099511627776 := root129_rdn_cert (81168631024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81168631024 : Int) * 68719476736 = (5073039439 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082P08AtanRatio) = q11EdgeS001G008082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082P08AtanUp_exact : rup q11EdgeS001G008082P08AtanRatio = q11EdgeS001G008082P08AtanUp := by
  have hBridge1 : q11EdgeS001G008082P08AtanRatio = N3.frac (106531378225000000000) (1443075823778793766799) := rfl
  have hInt2 : 0 < (1443075823778793766799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81168631025 : Int)-1) * 1443075823778793766799 < (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434714924500867427823 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 ≤ (81168631025 : Int) * 1443075823778793766799 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8360899277926338975 rfl
  have hBridge5 : (rup q11EdgeS001G008082P08AtanRatio) = N3.frac (81168631025) 1099511627776 := root129_rup_cert (81168631025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P08AtanUp = N3.frac (81168631025) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81168631025 : Int) * 1099511627776 = (81168631025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082P08AtanRatio) = q11EdgeS001G008082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082P08AtanH0 : Rat := ((8122965382151811941400675248440808642380969043947698935258742191354300334761501726418486618274100828818138607653 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS001G008082P08AtanH1 : Rat := ((572537388540277863692335810359854721632842548800219306228758822679527948603425927262716347 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS001G008082P08AtanH2 : Rat := ((72698523602980705729895873809317212558060258111522210866162633244773 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS001G008082P08AtanH3 : Rat := ((2198457418357452413214411495321753541204286335 : Rat) / (693 * 2 ^ 144))
def q11EdgeS001G008082P08AtanH4 : Rat := ((51714409749219252438167 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G008082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P08AtanP1 : Rat := ((25735729149649434721 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G008082P08AtanP2 : Rat := ((662327754864115616360646530314840347841 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G008082P08AtanP3 : Rat := ((17045487707478285442769525524932268402007559300768662787361 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G008082P08AtanP4 : Rat := ((438678054863340027507641139260982294440824360288693028116823728088641873361281 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G008082P08AtanP5 : Rat := ((11289699603857973917595857811802987602057702327247111838253307832435405289343313037975169858437601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G008082P08AtanP6 : Rat := ((290548651185793335119558755703676647184325965923607435998595406403609701664066282604255921640051838495273581901344321 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G008082P08AtanH6_exact : hsum (-q11EdgeS001G008082P08AtanDown ^ 2) 6 0 = q11EdgeS001G008082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge8 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (-25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082P08AtanH5_exact : hsum (-q11EdgeS001G008082P08AtanDown ^ 2) 5 1 = q11EdgeS001G008082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge8 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (-25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-25735729149649434721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH6)) = q11EdgeS001G008082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P08AtanDown ^ 2) 5 0 q11EdgeS001G008082P08AtanH6 q11EdgeS001G008082P08AtanH5 q11EdgeS001G008082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0658b980b4c4ad61 : q11EdgeS001G008082P08AtanH4 = N3.frac (51714409749219252438167) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanH4_exact : hsum (-q11EdgeS001G008082P08AtanDown ^ 2) 4 2 = q11EdgeS001G008082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge8 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (-25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P08AtanH4 = N3.frac (51714409749219252438167) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0658b980b4c4ad61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25735729149649434721 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-25735729149649434721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH5) = N3.frac (-25735729149649434721) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-25735729149649434721 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51714409749219252438167 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH5)) = N3.frac (51714409749219252438167) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51714409749219252438167 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51714409749219252438167 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH5)) = q11EdgeS001G008082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P08AtanDown ^ 2) 4 1 q11EdgeS001G008082P08AtanH5 q11EdgeS001G008082P08AtanH4 q11EdgeS001G008082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c671f92fe7032d35 : q11EdgeS001G008082P08AtanH3 = N3.frac (2198457418357452413214411495321753541204286335) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanH3_exact : hsum (-q11EdgeS001G008082P08AtanDown ^ 2) 3 3 = q11EdgeS001G008082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge8 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (-25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P08AtanH3 = N3.frac (2198457418357452413214411495321753541204286335) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_c671f92fe7032d35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P08AtanH4 = N3.frac (51714409749219252438167) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0658b980b4c4ad61
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-25735729149649434721 : Int) * (51714409749219252438167 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-1330908042439896828232087667204892555396407 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH4) = N3.frac (-1330908042439896828232087667204892555396407) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-1330908042439896828232087667204892555396407 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2198457418357452413214411495321753541204286335 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH4)) = N3.frac (2198457418357452413214411495321753541204286335) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2198457418357452413214411495321753541204286335 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2198457418357452413214411495321753541204286335 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH4)) = q11EdgeS001G008082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P08AtanDown ^ 2) 3 2 q11EdgeS001G008082P08AtanH4 q11EdgeS001G008082P08AtanH3 q11EdgeS001G008082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a296623caf5fe59 : q11EdgeS001G008082P08AtanH2 = N3.frac (72698523602980705729895873809317212558060258111522210866162633244773) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanH2_exact : hsum (-q11EdgeS001G008082P08AtanDown ^ 2) 2 4 = q11EdgeS001G008082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge8 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (-25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P08AtanH2 = N3.frac (72698523602980705729895873809317212558060258111522210866162633244773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_5a296623caf5fe59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P08AtanH3 = N3.frac (2198457418357452413214411495321753541204286335) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_c671f92fe7032d35
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-25735729149649434721 : Int) * (2198457418357452413214411495321753541204286335 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-56578904665884930352263875093279407786808600211664646614974837535 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH3) = N3.frac (-56578904665884930352263875093279407786808600211664646614974837535) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-56578904665884930352263875093279407786808600211664646614974837535 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72698523602980705729895873809317212558060258111522210866162633244773 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH3)) = N3.frac (72698523602980705729895873809317212558060258111522210866162633244773) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72698523602980705729895873809317212558060258111522210866162633244773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72698523602980705729895873809317212558060258111522210866162633244773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH3)) = q11EdgeS001G008082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P08AtanDown ^ 2) 2 3 q11EdgeS001G008082P08AtanH3 q11EdgeS001G008082P08AtanH2 q11EdgeS001G008082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_018d7f3042bc041f : q11EdgeS001G008082P08AtanH1 = N3.frac (572537388540277863692335810359854721632842548800219306228758822679527948603425927262716347) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanH1_exact : hsum (-q11EdgeS001G008082P08AtanDown ^ 2) 1 5 = q11EdgeS001G008082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge8 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (-25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P08AtanH1 = N3.frac (572537388540277863692335810359854721632842548800219306228758822679527948603425927262716347) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_018d7f3042bc041f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P08AtanH2 = N3.frac (72698523602980705729895873809317212558060258111522210866162633244773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_5a296623caf5fe59
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25735729149649434721 : Int) * (72698523602980705729895873809317212558060258111522210866162633244773 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-1870949513025707997130686249723348683184305370717307414977070632071270446050121477963333 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH2) = N3.frac (-1870949513025707997130686249723348683184305370717307414977070632071270446050121477963333) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-1870949513025707997130686249723348683184305370717307414977070632071270446050121477963333 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (572537388540277863692335810359854721632842548800219306228758822679527948603425927262716347 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH2)) = N3.frac (572537388540277863692335810359854721632842548800219306228758822679527948603425927262716347) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (572537388540277863692335810359854721632842548800219306228758822679527948603425927262716347 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (572537388540277863692335810359854721632842548800219306228758822679527948603425927262716347 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH2)) = q11EdgeS001G008082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P08AtanDown ^ 2) 1 4 q11EdgeS001G008082P08AtanH2 q11EdgeS001G008082P08AtanH1 q11EdgeS001G008082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4e89d99227923fae : q11EdgeS001G008082P08AtanH0 = N3.frac (8122965382151811941400675248440808642380969043947698935258742191354300334761501726418486618274100828818138607653) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanH0_exact : hsum (-q11EdgeS001G008082P08AtanDown ^ 2) 0 6 = q11EdgeS001G008082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge8 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (-25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P08AtanH0 = N3.frac (8122965382151811941400675248440808642380969043947698935258742191354300334761501726418486618274100828818138607653) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_4e89d99227923fae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P08AtanH1 = N3.frac (572537388540277863692335810359854721632842548800219306228758822679527948603425927262716347) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_018d7f3042bc041f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25735729149649434721 : Int) * (572537388540277863692335810359854721632842548800219306228758822679527948603425927262716347 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-14734667159520193236375019434244157475770988019629416742021025004803937260616530183230411129122727187516084187 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH1) = N3.frac (-14734667159520193236375019434244157475770988019629416742021025004803937260616530183230411129122727187516084187) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-14734667159520193236375019434244157475770988019629416742021025004803937260616530183230411129122727187516084187 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8122965382151811941400675248440808642380969043947698935258742191354300334761501726418486618274100828818138607653 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH1)) = N3.frac (8122965382151811941400675248440808642380969043947698935258742191354300334761501726418486618274100828818138607653) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8122965382151811941400675248440808642380969043947698935258742191354300334761501726418486618274100828818138607653 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8122965382151811941400675248440808642380969043947698935258742191354300334761501726418486618274100828818138607653 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P08AtanDown ^ 2)) * q11EdgeS001G008082P08AtanH1)) = q11EdgeS001G008082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P08AtanDown ^ 2) 0 5 q11EdgeS001G008082P08AtanH1 q11EdgeS001G008082P08AtanH0 q11EdgeS001G008082P08AtanH1_exact hBridge33
theorem q11EdgeS001G008082P08AtanP0_exact : (q11EdgeS001G008082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G008082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce5ee609dcddff10 : q11EdgeS001G008082P08AtanP1 = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanP1_exact : (q11EdgeS001G008082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G008082P08AtanP1 = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ce5ee609dcddff10
  have hBridge2 : q11EdgeS001G008082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge10 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25735729149649434721 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P08AtanP0 * (q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25735729149649434721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (25735729149649434721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P08AtanP0 * (q11EdgeS001G008082P08AtanDown ^ 2)) = q11EdgeS001G008082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08AtanDown ^ 2) 0 q11EdgeS001G008082P08AtanP0 q11EdgeS001G008082P08AtanP1 q11EdgeS001G008082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d3b512c2e3edc9b4 : q11EdgeS001G008082P08AtanP2 = N3.frac (662327754864115616360646530314840347841) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanP2_exact : (q11EdgeS001G008082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G008082P08AtanP2 = N3.frac (662327754864115616360646530314840347841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d3b512c2e3edc9b4
  have hBridge2 : q11EdgeS001G008082P08AtanP1 = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ce5ee609dcddff10
  have hBridge3 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge10 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25735729149649434721 : Int) * (25735729149649434721 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (662327754864115616360646530314840347841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P08AtanP1 * (q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (662327754864115616360646530314840347841) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (662327754864115616360646530314840347841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (662327754864115616360646530314840347841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P08AtanP1 * (q11EdgeS001G008082P08AtanDown ^ 2)) = q11EdgeS001G008082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08AtanDown ^ 2) 1 q11EdgeS001G008082P08AtanP1 q11EdgeS001G008082P08AtanP2 q11EdgeS001G008082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3e9de572a20291ef : q11EdgeS001G008082P08AtanP3 = N3.frac (17045487707478285442769525524932268402007559300768662787361) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanP3_exact : (q11EdgeS001G008082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G008082P08AtanP3 = N3.frac (17045487707478285442769525524932268402007559300768662787361) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_3e9de572a20291ef
  have hBridge2 : q11EdgeS001G008082P08AtanP2 = N3.frac (662327754864115616360646530314840347841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d3b512c2e3edc9b4
  have hBridge3 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge10 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (662327754864115616360646530314840347841 : Int) * (25735729149649434721 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (17045487707478285442769525524932268402007559300768662787361 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P08AtanP2 * (q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (17045487707478285442769525524932268402007559300768662787361) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17045487707478285442769525524932268402007559300768662787361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (17045487707478285442769525524932268402007559300768662787361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P08AtanP2 * (q11EdgeS001G008082P08AtanDown ^ 2)) = q11EdgeS001G008082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08AtanDown ^ 2) 2 q11EdgeS001G008082P08AtanP2 q11EdgeS001G008082P08AtanP3 q11EdgeS001G008082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6660d7c0519a7f77 : q11EdgeS001G008082P08AtanP4 = N3.frac (438678054863340027507641139260982294440824360288693028116823728088641873361281) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanP4_exact : (q11EdgeS001G008082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G008082P08AtanP4 = N3.frac (438678054863340027507641139260982294440824360288693028116823728088641873361281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6660d7c0519a7f77
  have hBridge2 : q11EdgeS001G008082P08AtanP3 = N3.frac (17045487707478285442769525524932268402007559300768662787361) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_3e9de572a20291ef
  have hBridge3 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge10 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17045487707478285442769525524932268402007559300768662787361 : Int) * (25735729149649434721 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (438678054863340027507641139260982294440824360288693028116823728088641873361281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P08AtanP3 * (q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (438678054863340027507641139260982294440824360288693028116823728088641873361281) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (438678054863340027507641139260982294440824360288693028116823728088641873361281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (438678054863340027507641139260982294440824360288693028116823728088641873361281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P08AtanP3 * (q11EdgeS001G008082P08AtanDown ^ 2)) = q11EdgeS001G008082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08AtanDown ^ 2) 3 q11EdgeS001G008082P08AtanP3 q11EdgeS001G008082P08AtanP4 q11EdgeS001G008082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_94fb2f4db6f7f28b : q11EdgeS001G008082P08AtanP5 = N3.frac (11289699603857973917595857811802987602057702327247111838253307832435405289343313037975169858437601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanP5_exact : (q11EdgeS001G008082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G008082P08AtanP5 = N3.frac (11289699603857973917595857811802987602057702327247111838253307832435405289343313037975169858437601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_94fb2f4db6f7f28b
  have hBridge2 : q11EdgeS001G008082P08AtanP4 = N3.frac (438678054863340027507641139260982294440824360288693028116823728088641873361281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6660d7c0519a7f77
  have hBridge3 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge10 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (438678054863340027507641139260982294440824360288693028116823728088641873361281 : Int) * (25735729149649434721 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (11289699603857973917595857811802987602057702327247111838253307832435405289343313037975169858437601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P08AtanP4 * (q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (11289699603857973917595857811802987602057702327247111838253307832435405289343313037975169858437601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11289699603857973917595857811802987602057702327247111838253307832435405289343313037975169858437601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (11289699603857973917595857811802987602057702327247111838253307832435405289343313037975169858437601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P08AtanP4 * (q11EdgeS001G008082P08AtanDown ^ 2)) = q11EdgeS001G008082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08AtanDown ^ 2) 4 q11EdgeS001G008082P08AtanP4 q11EdgeS001G008082P08AtanP5 q11EdgeS001G008082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_623946b33c2b6e60 : q11EdgeS001G008082P08AtanP6 = N3.frac (290548651185793335119558755703676647184325965923607435998595406403609701664066282604255921640051838495273581901344321) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanP6_exact : (q11EdgeS001G008082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G008082P08AtanP6 = N3.frac (290548651185793335119558755703676647184325965923607435998595406403609701664066282604255921640051838495273581901344321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_623946b33c2b6e60
  have hBridge2 : q11EdgeS001G008082P08AtanP5 = N3.frac (11289699603857973917595857811802987602057702327247111838253307832435405289343313037975169858437601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_94fb2f4db6f7f28b
  have hBridge3 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5073039439 : Int) * (5073039439 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25735729149649434721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P08AtanDown ^ 2) = (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanDown) := pow_two q11EdgeS001G008082P08AtanDown
  have hBridge10 : (q11EdgeS001G008082P08AtanDown ^ 2) = N3.frac (25735729149649434721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11289699603857973917595857811802987602057702327247111838253307832435405289343313037975169858437601 : Int) * (25735729149649434721 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (290548651185793335119558755703676647184325965923607435998595406403609701664066282604255921640051838495273581901344321 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P08AtanP5 * (q11EdgeS001G008082P08AtanDown ^ 2)) = N3.frac (290548651185793335119558755703676647184325965923607435998595406403609701664066282604255921640051838495273581901344321) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290548651185793335119558755703676647184325965923607435998595406403609701664066282604255921640051838495273581901344321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (290548651185793335119558755703676647184325965923607435998595406403609701664066282604255921640051838495273581901344321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P08AtanP5 * (q11EdgeS001G008082P08AtanDown ^ 2)) = q11EdgeS001G008082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P08AtanDown ^ 2) 5 q11EdgeS001G008082P08AtanP5 q11EdgeS001G008082P08AtanP6 q11EdgeS001G008082P08AtanP5_exact hBridge19
def q11EdgeS001G008082P08AtanSeries : QI := ⟨((194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437 : Rat) / (3465 * 2 ^ 468)), ((194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067 : Rat) / (3465 * 2 ^ 468))⟩
def q11EdgeS001G008082P08AtanShifted : QI := ⟨((194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437 : Rat) / (3465 * 2 ^ 468)), ((194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067 : Rat) / (3465 * 2 ^ 468))⟩
def q11EdgeS001G008082P08AtanPositive : QI := ⟨((75409193146976740982096996293843301104535280310010516151532617473845075336412600531693196866897738467778016688554332385106539805345533766135646110114933352809 : Rat) / (66089630126953125 * 2 ^ 468)), ((75409193147022567147722353593230671536153652381519707397740257332824917590565833282370524248293429377621980999351303054404950579665289412678643063629541299863 : Rat) / (66089630126953125 * 2 ^ 468))⟩
def q11EdgeS001G008082P08AtanValue : QI := ⟨((1646087164537 : Rat) / 1099511627776), ((1646087164539 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0b2488405e0890b2 : q11EdgeS001G008082P08AtanSeries.lo = N3.frac (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bac5745539a498d : q11EdgeS001G008082P08AtanSeries.hi = N3.frac (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanSeries_exact : atser q11EdgeS001G008082P08AtanRatio = q11EdgeS001G008082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082P08AtanRatio q11EdgeS001G008082P08AtanDown q11EdgeS001G008082P08AtanUp q11EdgeS001G008082P08AtanH0 q11EdgeS001G008082P08AtanP6 q11EdgeS001G008082P08AtanSeries
    q11EdgeS001G008082P08AtanDown_exact q11EdgeS001G008082P08AtanUp_exact q11EdgeS001G008082P08AtanH0_exact q11EdgeS001G008082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P08AtanDown = N3.frac (5073039439) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G008082P08AtanUp = N3.frac (81168631025) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082P08AtanH0 = N3.frac (8122965382151811941400675248440808642380969043947698935258742191354300334761501726418486618274100828818138607653) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_4e89d99227923fae
  have hBridge7 : q11EdgeS001G008082P08AtanP6 = N3.frac (290548651185793335119558755703676647184325965923607435998595406403609701664066282604255921640051838495273581901344321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_623946b33c2b6e60
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (5073039439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5073039439 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5073039439 : Int) * (8122965382151811941400675248440808642380969043947698935258742191354300334761501726418486618274100828818138607653 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (41208123745287848664036782436571345499850702822984800951865906806273650420496000916987570833198251616857004915192216226667 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanH0) = N3.frac (41208123745287848664036782436571345499850702822984800951865906806273650420496000916987570833198251616857004915192216226667) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5073039439 : Int) * (290548651185793335119558755703676647184325965923607435998595406403609701664066282604255921640051838495273581901344321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1473964766413783705564865347962517828469373927762230583974542845289745168504832180761509919729276538690981296080316347551675919 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanP6) = N3.frac (1473964766413783705564865347962517828469373927762230583974542845289745168504832180761509919729276538690981296080316347551675919) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1473964766413783705564865347962517828469373927762230583974542845289745168504832180761509919729276538690981296080316347551675919 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (113381905108752592735758872920193679113028763674017737228810988099211166808064013904731532286867426053152407390793565196282763 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanP6) / (13 : Rat)) = N3.frac (113381905108752592735758872920193679113028763674017737228810988099211166808064013904731532286867426053152407390793565196282763) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((41208123745287848664036782436571345499850702822984800951865906806273650420496000916987570833198251616857004915192216226667 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (113381905108752592735758872920193679113028763674017737228810988099211166808064013904731532286867426053152407390793565196282763 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanH0) - ((q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanP6) / (13 : Rat))) = N3.frac (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((41208123745287848664036782436571345499850702822984800951865906806273650420496000916987570833198251616857004915192216226667 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (113381905108752592735758872920193679113028763674017737228810988099211166808064013904731532286867426053152407390793565196282763 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (194599862396692482421719045045793018166687510809272242247789791816287302630087953905502603830871484185019830492519436224547221712553067108605027 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanH0) + ((q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanP6) / (13 : Rat))) = N3.frac (194599862396692482421719045045793018166687510809272242247789791816287302630087953905502603830871484185019830492519436224547221712553067108605027) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((81168631025 : Int) * 68719476736 - (5073039439 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G008082P08AtanUp - q11EdgeS001G008082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((194599862396692482421719045045793018166687510809272242247789791816287302630087953905502603830871484185019830492519436224547221712553067108605027 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 468 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanH0) + ((q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P08AtanUp - q11EdgeS001G008082P08AtanDown)) = N3.frac (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082P08AtanSeries.lo = N3.frac (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b2488405e0890b2
  have hBridge52 : q11EdgeS001G008082P08AtanSeries.hi = N3.frac (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6bac5745539a498d
  have hInt53 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanH0) - ((q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanP6) / (13 : Rat))) = q11EdgeS001G008082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanH0) + ((q11EdgeS001G008082P08AtanDown * q11EdgeS001G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P08AtanUp - q11EdgeS001G008082P08AtanDown)) = q11EdgeS001G008082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a69740c25b92834c : q11EdgeS001G008082P08AtanShifted.lo = N3.frac (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00cf7bbf23e63e2d : q11EdgeS001G008082P08AtanShifted.hi = N3.frac (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanShifted_exact : atanS q11EdgeS001G008082P08AtanReduced = q11EdgeS001G008082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082P08AtanReduced q11EdgeS001G008082P08AtanRatio q11EdgeS001G008082P08AtanIndex q11EdgeS001G008082P08AtanSeries q11EdgeS001G008082P08AtanShifted
    q11EdgeS001G008082P08AtanIndex_exact q11EdgeS001G008082P08AtanRatio_exact q11EdgeS001G008082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P08AtanSeries.lo = N3.frac (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b2488405e0890b2
  have hBridge5 : q11EdgeS001G008082P08AtanSeries.hi = N3.frac (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6bac5745539a498d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) + (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437 : Int) * 1) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437 : Int) * 1 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082P08AtanSeries.lo) = N3.frac (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) + (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067 : Int) * 1) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067 : Int) * 1 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082P08AtanSeries.hi) = N3.frac (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082P08AtanShifted.lo = N3.frac (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a69740c25b92834c
  have hBridge17 : q11EdgeS001G008082P08AtanShifted.hi = N3.frac (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_00cf7bbf23e63e2d
  have hInt18 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082P08AtanSeries.lo) = q11EdgeS001G008082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082P08AtanSeries.hi) = q11EdgeS001G008082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_57bdc491c9b3b7f8 : q11EdgeS001G008082P08AtanPositive.lo = N3.frac (75409193146976740982096996293843301104535280310010516151532617473845075336412600531693196866897738467778016688554332385106539805345533766135646110114933352809) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d108831ef195236 : q11EdgeS001G008082P08AtanPositive.hi = N3.frac (75409193147022567147722353593230671536153652381519707397740257332824917590565833282370524248293429377621980999351303054404950579665289412678643063629541299863) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P08AtanPositive_exact : atanP q11EdgeS001G008082P08AtanMagnitude = q11EdgeS001G008082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082P08AtanMagnitude q11EdgeS001G008082P08AtanReduced q11EdgeS001G008082P08AtanShifted q11EdgeS001G008082P08AtanPositive
    q11EdgeS001G008082P08AtanReduced_exact q11EdgeS001G008082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P08AtanMagnitude = N3.frac (1443075823778793766799) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (1443075823778793766799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1336544445553793766798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082P08AtanShifted.lo = N3.frac (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a69740c25b92834c
  have hBridge24 : q11EdgeS001G008082P08AtanShifted.hi = N3.frac (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_00cf7bbf23e63e2d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) - (194599862399094307544251200917902819453701457067374055864334092924528730566795369613389227026829862014307541402046301361042537556649915972820067 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) = (75409193146976740982096996293843301104535280310010516151532617473845075336412600531693196866897738467778016688554332385106539805345533766135646110114933352809 : Int) * 100000000000000000000 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P08AtanShifted.hi) = N3.frac (75409193146976740982096996293843301104535280310010516151532617473845075336412600531693196866897738467778016688554332385106539805345533766135646110114933352809) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) - (194599862396691696685116641390325359357698173867075988958457530873368306969940426372116623947255124395501082501256887878364003513146256869057437 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) = (75409193147022567147722353593230671536153652381519707397740257332824917590565833282370524248293429377621980999351303054404950579665289412678643063629541299863 : Int) * 200000000000000000000 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P08AtanShifted.lo) = N3.frac (75409193147022567147722353593230671536153652381519707397740257332824917590565833282370524248293429377621980999351303054404950579665289412678643063629541299863) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082P08AtanPositive.lo = N3.frac (75409193146976740982096996293843301104535280310010516151532617473845075336412600531693196866897738467778016688554332385106539805345533766135646110114933352809) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_57bdc491c9b3b7f8
  have hBridge46 : q11EdgeS001G008082P08AtanPositive.hi = N3.frac (75409193147022567147722353593230671536153652381519707397740257332824917590565833282370524248293429377621980999351303054404950579665289412678643063629541299863) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8d108831ef195236
  have hInt47 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (75409193146976740982096996293843301104535280310010516151532617473845075336412600531693196866897738467778016688554332385106539805345533766135646110114933352809 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) = (75409193146976740982096996293843301104535280310010516151532617473845075336412600531693196866897738467778016688554332385106539805345533766135646110114933352809 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P08AtanShifted.hi) = q11EdgeS001G008082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (75409193147022567147722353593230671536153652381519707397740257332824917590565833282370524248293429377621980999351303054404950579665289412678643063629541299863 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) = (75409193147022567147722353593230671536153652381519707397740257332824917590565833282370524248293429377621980999351303054404950579665289412678643063629541299863 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P08AtanShifted.lo) = q11EdgeS001G008082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082P08AtanValue_exact : atanI q11EdgeS001G008082P08AtanArgument = q11EdgeS001G008082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082P08AtanArgument q11EdgeS001G008082P08AtanMagnitude q11EdgeS001G008082P08AtanPositive q11EdgeS001G008082P08AtanValue
    q11EdgeS001G008082P08AtanMagnitude_exact q11EdgeS001G008082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P08AtanArgument = N3.frac (1443075823778793766799) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (1443075823778793766799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443075823778793766799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P08AtanPositive.lo = N3.frac (75409193146976740982096996293843301104535280310010516151532617473845075336412600531693196866897738467778016688554332385106539805345533766135646110114933352809) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_57bdc491c9b3b7f8
  have hBridge10 : q11EdgeS001G008082P08AtanPositive.hi = N3.frac (75409193147022567147722353593230671536153652381519707397740257332824917590565833282370524248293429377621980999351303054404950579665289412678643063629541299863) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8d108831ef195236
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1646087164537 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) ≤ (75409193146976740982096996293843301104535280310010516151532617473845075336412600531693196866897738467778016688554332385106539805345533766135646110114933352809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31983842890451230619893484764397870048888131294214702854317558657087290981528646196921686021925683350018643421111152995431631037369318700352909192776892022784 rfl
  have hInt13 : (75409193146976740982096996293843301104535280310010516151532617473845075336412600531693196866897738467778016688554332385106539805345533766135646110114933352809 : Int) * 1099511627776 < ((1646087164537 : Int)+1) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18386080703234326895174655122240844181819215001416438723189712146131011684729829889583353792538131743342199326203093135362316855493676960447090807223107977215 rfl
  have hBridge14 : (rdn q11EdgeS001G008082P08AtanPositive.lo) = N3.frac (1646087164537) 1099511627776 := root129_rdn_cert (1646087164537 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1646087164539 : Int)-1) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) < (75409193147022567147722353593230671536153652381519707397740257332824917590565833282370524248293429377621980999351303054404950579665289412678643063629541299863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32000321258234854335836375722767130190468725061635649510915735489595026545092365766048337242165529789884993123820725226848793189564210571808497252586055794687 rfl
  have hInt17 : (75409193147022567147722353593230671536153652381519707397740257332824917590565833282370524248293429377621980999351303054404950579665289412678643063629541299863 : Int) * 1099511627776 ≤ (1646087164539 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18369602335450703179231764163871584040238621233995492066591535313623276121166110320456702572298285303475849623493520903945154703298785088991502747413944205312 rfl
  have hBridge18 : (rup q11EdgeS001G008082P08AtanPositive.hi) = N3.frac (1646087164539) 1099511627776 := root129_rup_cert (1646087164539 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082P08AtanValue.lo = N3.frac (1646087164537) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G008082P08AtanValue.hi = N3.frac (1646087164539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646087164537 : Int) * 1099511627776 = (1646087164537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082P08AtanPositive.lo) = q11EdgeS001G008082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646087164539 : Int) * 1099511627776 = (1646087164539 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082P08AtanPositive.hi) = q11EdgeS001G008082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082P08 : EV := ⟨⟨((-471867723499 : Rat) / 549755813888), ((-235933861245 : Rat) / 274877906944)⟩, ⟨((318785063487 : Rat) / 2199023255552), ((159392533493 : Rat) / 1099511627776)⟩, ⟨((1646087164537 : Rat) / 1099511627776), ((1646087164539 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G008082P08AtU_exact : edge q11EdgeS001G008082P08U q11EdgeS001G008082Y = q11EdgeS001G008082P08 := by
  refine q11Edge082_exact q11EdgeS001G008082P08U q11EdgeS001G008082Y q11EdgeS001G008082P08LogArgument q11EdgeS001G008082P08AtanArgument q11EdgeS001G008082P08LogValue q11EdgeS001G008082P08AtanValue q11EdgeS001G008082P08
    q11EdgeS001G008082P08LogArgument_exact q11EdgeS001G008082P08AtanArgument_exact q11EdgeS001G008082P08LogValue_exact q11EdgeS001G008082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P08U = N3.frac (1443075823778793766799) (1251731307114131005000) := rfl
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
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (1443075823778793766799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443075823778793766799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082P08LogValue.lo = N3.frac (318785063487) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G008082P08LogValue.hi = N3.frac (159392533493) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318785063487 : Int) * (2199023255552 : Int) = (318785063487 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.lo) = N3.frac (318785063487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159392533493 : Int) * (1099511627776 : Int) = (159392533493 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.hi) = N3.frac (159392533493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082P08AtanValue.lo = N3.frac (1646087164537) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G008082P08AtanValue.hi = N3.frac (1646087164539) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318785063487 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880238192065 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880238192065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550517250809295340127704317952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1443075823778793766799 : Int) * (-1880238192065 : Int) * (550517250809295340127704317952000 : Int) = (-542665255582909945714528596449987 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.lo) - (1 : Rat))) = N3.frac (-542665255582909945714528596449987) (550517250809295340127704317952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (1646087164537 : Int) * (4300916021947619844747689984 : Int) = (547999794739402981271328125 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082P08AtanValue.lo) = N3.frac (547999794739402981271328125) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550517250809295340127704317952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (550517250809295340127704317952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-542665255582909945714528596449987 : Int) * 4300916021947619844747689984 + (547999794739402981271328125 : Int) * 550517250809295340127704317952000) * (550517250809295340127704317952000 : Int) = (-472521281856266364111798596449987 : Int) * 550517250809295340127704317952000 * 4300916021947619844747689984 := rfl
  have hBridge57 : ((q11EdgeS001G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P08AtanValue.lo)) = N3.frac (-472521281856266364111798596449987) (550517250809295340127704317952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159392533493 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940119094283 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.hi) - (1 : Rat)) = N3.frac (-940119094283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1443075823778793766799 : Int) * (-940119094283 : Int) * (1376293127023238350319260794880000 : Int) = (-1356663136432613710585321796110117 : Int) * 1251731307114131005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1356663136432613710585321796110117) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (1646087164539 : Int) * (4300916021947619844747689984 : Int) = (547999794740068802385234375 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082P08AtanValue.hi) = N3.frac (547999794740068802385234375) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1356663136432613710585321796110117 : Int) * 4300916021947619844747689984 + (547999794740068802385234375 : Int) * 1376293127023238350319260794880000) * (1376293127023238350319260794880000 : Int) = (-1181303202115791693822046796110117 : Int) * 1376293127023238350319260794880000 * 4300916021947619844747689984 := rfl
  have hBridge77 : ((q11EdgeS001G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P08AtanValue.hi)) = N3.frac (-1181303202115791693822046796110117) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (550517250809295340127704317952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-943735446998 : Int) * 550517250809295340127704317952000 ≤ (-472521281856266364111798596449987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34890198416697676208094564057088 rfl
  have hInt80 : (-472521281856266364111798596449987 : Int) * 1099511627776 < ((-943735446998 : Int)+1) * 550517250809295340127704317952000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515627052392597663919609753894911 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P08AtanValue.lo))) = N3.frac (-943735446998) 1099511627776 := root129_rdn_cert (-943735446998 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376293127023238350319260794880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-943735444980 : Int)-1) * 1376293127023238350319260794880000 < (-1181303202115791693822046796110117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232547956953074003984238885470207 rfl
  have hInt84 : (-1181303202115791693822046796110117 : Int) * 1099511627776 ≤ (-943735444980 : Int) * 1376293127023238350319260794880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1143745170070164346335021909409792 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P08AtanValue.hi))) = N3.frac (-943735444980) 1099511627776 := root129_rup_cert (-943735444980 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082P08.g.lo = N3.frac (-471867723499) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-943735446998 : Int) * 549755813888 = (-471867723499 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P08AtanValue.lo))) = q11EdgeS001G008082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082P08.g.hi = N3.frac (-235933861245) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-943735444980 : Int) * 274877906944 = (-235933861245 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P08AtanValue.hi))) = q11EdgeS001G008082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082P08.l.lo = N3.frac (318785063487) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318785063487 : Int) * 2199023255552 = (318785063487 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.lo) = q11EdgeS001G008082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082P08.l.hi = N3.frac (159392533493) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159392533493 : Int) * 1099511627776 = (159392533493 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P08LogValue.hi) = q11EdgeS001G008082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082P08.a.lo = N3.frac (1646087164537) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1646087164537 : Int) * 1099511627776 = (1646087164537 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G008082P08AtanValue.lo = q11EdgeS001G008082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082P08.a.hi = N3.frac (1646087164539) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1646087164539 : Int) * 1099511627776 = (1646087164539 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G008082P08AtanValue.hi = q11EdgeS001G008082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082P08_exact : edge (q11EdgeS001G008082X - pinnedEdge 8) q11EdgeS001G008082Y = q11EdgeS001G008082P08 := by
  rw [q11EdgeS001G008082P08U_exact]
  exact q11EdgeS001G008082P08AtU_exact

end Li2Lean.P0.Q11Data
end
