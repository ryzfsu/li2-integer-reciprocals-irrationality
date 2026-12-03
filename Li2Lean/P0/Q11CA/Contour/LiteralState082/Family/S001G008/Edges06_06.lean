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
def q11EdgeS001G008082P06U : Rat := ((1756008650557326518049 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082P06LogArgument : Rat := ((3094915315378680877598088095420622322766401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082P06AtanArgument : Rat := ((1756008650557326518049 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082P06U_exact : q11EdgeS001G008082X - pinnedEdge 6 = q11EdgeS001G008082P06U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 32 - (32 : Int) * 1251731307114131005000) * (1251731307114131005000 : Int) = (1756008650557326518049 : Int) * 1251731307114131005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G008082X - pinnedEdge 6) = N3.frac (1756008650557326518049) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082P06U = N3.frac (1756008650557326518049) (1251731307114131005000) := rfl
  have hInt9 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1756008650557326518049 : Int) * 1251731307114131005000 = (1756008650557326518049 : Int) * 1251731307114131005000 := rfl
  have hBridge12 : (q11EdgeS001G008082X - pinnedEdge 6) = q11EdgeS001G008082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082P06LogArgument_exact : q11EdgeS001G008082P06U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082P06LogArgument := by
  have hBridge1 : q11EdgeS001G008082P06U = N3.frac (1756008650557326518049) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1756008650557326518049 : Int) * (1756008650557326518049 : Int) * (1566831265209650953128772956302310025000000 : Int) = (3083566380832162873447463095420622322766401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082P06U * q11EdgeS001G008082P06U) = N3.frac (3083566380832162873447463095420622322766401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06U ^ 2) = (q11EdgeS001G008082P06U * q11EdgeS001G008082P06U) := pow_two q11EdgeS001G008082P06U
  have hBridge8 : (q11EdgeS001G008082P06U ^ 2) = N3.frac (3083566380832162873447463095420622322766401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3083566380832162873447463095420622322766401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (3094915315378680877598088095420622322766401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082P06U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (3094915315378680877598088095420622322766401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082P06LogArgument = N3.frac (3094915315378680877598088095420622322766401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3094915315378680877598088095420622322766401 : Int) * 1566831265209650953128772956302310025000000 = (3094915315378680877598088095420622322766401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082P06U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082P06AtanArgument_exact : q11EdgeS001G008082P06U / q11EdgeS001G008082Y = q11EdgeS001G008082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G008082P06U = N3.frac (1756008650557326518049) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1756008650557326518049 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (1756008650557326518049 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082P06U / q11EdgeS001G008082Y) = N3.frac (1756008650557326518049) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082P06AtanArgument = N3.frac (1756008650557326518049) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1756008650557326518049 : Int) * 106531378225000000000 = (1756008650557326518049 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082P06U / q11EdgeS001G008082Y) = q11EdgeS001G008082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082P06LogK : Int := 1
def q11EdgeS001G008082P06LogDown : Rat := ((1085916349705 : Rat) / 1099511627776)
def q11EdgeS001G008082P06LogUp : Rat := ((542958174853 : Rat) / 549755813888)
def q11EdgeS001G008082P06LogY : Rat := ((-13595278071 : Rat) / 2185427977481)
theorem q11EdgeS001G008082P06LogK_exact : logRed q11EdgeS001G008082P06LogArgument = q11EdgeS001G008082P06LogK := by
  have hBridge1 : q11EdgeS001G008082P06LogArgument = N3.frac (3094915315378680877598088095420622322766401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-82537332795810842910099226361513322806399 : Int) * 3094915315378680877598088095420622322766401 + (163033544857226165391822421841644841528025 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082P06LogArgument.num = (3094915315378680877598088095420622322766401 : Int) ∧ q11EdgeS001G008082P06LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (-82537332795810842910099226361513322806399) (163033544857226165391822421841644841528025) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3094915315378680877598088095420622322766401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3094915315378680877598088095420622322766401 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3094915315378680877598088095420622322766401 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3094915315378680877598088095420622322766401 : Int) * 1 * (3133662530419301906257545912604620050000000 : Int) = (3094915315378680877598088095420622322766401 : Int) * 1566831265209650953128772956302310025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082P06LogArgument / pow2z (1 : Int)) = N3.frac (3094915315378680877598088095420622322766401) (3133662530419301906257545912604620050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3133662530419301906257545912604620050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3133662530419301906257545912604620049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3094915315378680877598088095420622322766401 : Int) * 3 ≤ (4 : Int) * 3133662530419301906257545912604620050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3249904175541164992235919364156613231700797 rfl
  have hBridge42 : (q11EdgeS001G008082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3133662530419301906257545912604620050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3133662530419301906257545912604620049999999 rfl
  have hInt45 : (2 : Int) * 3133662530419301906257545912604620050000000 ≤ (3094915315378680877598088095420622322766401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3017420885297438820279172461052626868299203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G008082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G008082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3094915315378680877598088095420622322766401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G008082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G008082P06LogDown_exact : rdn (q11EdgeS001G008082P06LogArgument / pow2z q11EdgeS001G008082P06LogK) = q11EdgeS001G008082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P06LogArgument = N3.frac (3094915315378680877598088095420622322766401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3133662530419301906257545912604620050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3094915315378680877598088095420622322766401 : Int) * 1 * (3133662530419301906257545912604620050000000 : Int) = (3094915315378680877598088095420622322766401 : Int) * 1566831265209650953128772956302310025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P06LogArgument / pow2z q11EdgeS001G008082P06LogK) = N3.frac (3094915315378680877598088095420622322766401) (3133662530419301906257545912604620050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3133662530419301906257545912604620050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085916349705 : Int) * 3133662530419301906257545912604620050000000 ≤ (3094915315378680877598088095420622322766401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623968457975699874324107889353041661154176 rfl
  have hInt18 : (3094915315378680877598088095420622322766401 : Int) * 1099511627776 < ((1085916349705 : Int)+1) * 3133662530419301906257545912604620050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2509694072443602031933438023251578388845823 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082P06LogArgument / pow2z q11EdgeS001G008082P06LogK)) = N3.frac (1085916349705) 1099511627776 := root129_rdn_cert (1085916349705 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P06LogDown = N3.frac (1085916349705) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085916349705 : Int) * 1099511627776 = (1085916349705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082P06LogArgument / pow2z q11EdgeS001G008082P06LogK)) = q11EdgeS001G008082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P06LogUp_exact : rup (q11EdgeS001G008082P06LogArgument / pow2z q11EdgeS001G008082P06LogK) = q11EdgeS001G008082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P06LogArgument = N3.frac (3094915315378680877598088095420622322766401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3133662530419301906257545912604620050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3094915315378680877598088095420622322766401 : Int) * 1 * (3133662530419301906257545912604620050000000 : Int) = (3094915315378680877598088095420622322766401 : Int) * 1566831265209650953128772956302310025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P06LogArgument / pow2z q11EdgeS001G008082P06LogK) = N3.frac (3094915315378680877598088095420622322766401) (3133662530419301906257545912604620050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3133662530419301906257545912604620050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085916349706 : Int)-1) * 3133662530419301906257545912604620050000000 < (3094915315378680877598088095420622322766401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623968457975699874324107889353041661154175 rfl
  have hInt18 : (3094915315378680877598088095420622322766401 : Int) * 1099511627776 ≤ (1085916349706 : Int) * 3133662530419301906257545912604620050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2509694072443602031933438023251578388845824 rfl
  have hBridge19 : (rup (q11EdgeS001G008082P06LogArgument / pow2z q11EdgeS001G008082P06LogK)) = N3.frac (1085916349706) 1099511627776 := root129_rup_cert (1085916349706 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P06LogUp = N3.frac (542958174853) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085916349706 : Int) * 549755813888 = (542958174853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082P06LogArgument / pow2z q11EdgeS001G008082P06LogK)) = q11EdgeS001G008082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P06LogY_exact : logCoordinate q11EdgeS001G008082P06LogDown = q11EdgeS001G008082P06LogY := by
  have hBridge1 : q11EdgeS001G008082P06LogDown = N3.frac (1085916349705) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1085916349705 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13595278071 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082P06LogDown - (1 : Rat)) = N3.frac (-13595278071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1085916349705 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185427977481 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082P06LogDown + (1 : Rat)) = N3.frac (2185427977481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13595278071 : Int) * 1099511627776 * (2185427977481 : Int) = (-13595278071 : Int) * 1099511627776 * (2185427977481 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082P06LogDown - (1 : Rat)) / (q11EdgeS001G008082P06LogDown + (1 : Rat))) = N3.frac (-13595278071) (2185427977481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082P06LogDown = ((q11EdgeS001G008082P06LogDown - (1 : Rat)) / (q11EdgeS001G008082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082P06LogDown = N3.frac (-13595278071) (2185427977481) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt23 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13595278071 : Int) * 2185427977481 = (-13595278071 : Int) * 2185427977481 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082P06LogDown = q11EdgeS001G008082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082P06LogH0 : Rat := ((136688909047568108317073955904930469571382882666756131121157624674068697312108394700739410721586129128885899100904594403889876 : Rat) / 136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055)
def q11EdgeS001G008082P06LogH1 : Rat := ((28619679246678612547027390078268680286739164418105067259856802703971550063999455794224793825747734743 : Rat) / 85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765)
def q11EdgeS001G008082P06LogH2 : Rat := ((1198460380815432075955424338496876681149444817019219808149434406988957636256 : Rat) / 5992136262289105076929860264289655012269044098580241966928572913220018848455)
def q11EdgeS001G008082P06LogH3 : Rat := ((35847073932398636484906645201810183615402381476593 : Rat) / 250921964671682094896222395802692994906130016343531)
def q11EdgeS001G008082P06LogH4 : Rat := ((52538713376596086995488340 : Rat) / 472833449030912730067430739)
def q11EdgeS001G008082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P06LogP1 : Rat := ((184831585827813481041 : Rat) / 4776095444756694243105361)
def q11EdgeS001G008082P06LogP2 : Rat := ((34162715119624381255626119363218066443681 : Rat) / 22811087697425644990565672345699363173284546940321)
def q11EdgeS001G008082P06LogP3 : Rat := ((6314348811743995117109927588898394257488594303109799787751921 : Rat) / 108947932041620092307815641168902818404891710883277126671428598422182160881)
def q11EdgeS001G008082P06LogP4 : Rat := ((1167091104344612302084587115514594231391938741212632456213975999164265678744829761 : Rat) / 520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041)
def q11EdgeS001G008082P06LogP5 : Rat := ((215715299621548827784291509293335263347382222488414327093529206219279384186904573577121313034346061201 : Rat) / 2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801)
def q11EdgeS001G008082P06LogP6 : Rat := ((39871000916372803087779282788796760026904728116031199846298863832893278323472722368296736444779845549202492900847039190241 : Rat) / 11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161)
theorem q11EdgeS001G008082P06LogH6_exact : hsum (q11EdgeS001G008082P06LogY ^ 2) 6 0 = q11EdgeS001G008082P06LogH6 := by
  have hBridge1 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt2 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge6 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge8 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082P06LogH5_exact : hsum (q11EdgeS001G008082P06LogY ^ 2) 5 1 = q11EdgeS001G008082P06LogH5 := by
  have hBridge1 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt2 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge6 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge8 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (184831585827813481041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4776095444756694243105361 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH6)) = q11EdgeS001G008082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 5 0 q11EdgeS001G008082P06LogH6 q11EdgeS001G008082P06LogH5 q11EdgeS001G008082P06LogH6_exact hBridge32
theorem q11EdgeS001G008082P06LogH4_exact : hsum (q11EdgeS001G008082P06LogY ^ 2) 4 2 = q11EdgeS001G008082P06LogH4 := by
  have hBridge1 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt2 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge6 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge8 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P06LogH4 = N3.frac (52538713376596086995488340) (472833449030912730067430739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52537049892323636674158971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (184831585827813481041 : Int) * (1 : Int) * (52537049892323636674158971 : Int) = (184831585827813481041 : Int) * 4776095444756694243105361 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH5) = N3.frac (184831585827813481041) (52537049892323636674158971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52537049892323636674158971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472833449030912730067430739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52537049892323636674158971 + (184831585827813481041 : Int) * 9) * (472833449030912730067430739 : Int) = (52538713376596086995488340 : Int) * 9 * 52537049892323636674158971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH5)) = N3.frac (52538713376596086995488340) (472833449030912730067430739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472833449030912730067430739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472833449030912730067430739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52538713376596086995488340 : Int) * 472833449030912730067430739 = (52538713376596086995488340 : Int) * 472833449030912730067430739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH5)) = q11EdgeS001G008082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 4 1 q11EdgeS001G008082P06LogH5 q11EdgeS001G008082P06LogH4 q11EdgeS001G008082P06LogH5_exact hBridge32
theorem q11EdgeS001G008082P06LogH3_exact : hsum (q11EdgeS001G008082P06LogY ^ 2) 3 3 = q11EdgeS001G008082P06LogH3 := by
  have hBridge1 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt2 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge6 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge8 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P06LogH3 = N3.frac (35847073932398636484906645201810183615402381476593) (250921964671682094896222395802692994906130016343531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P06LogH4 = N3.frac (52538713376596086995488340) (472833449030912730067430739) := rfl
  have hInt19 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472833449030912730067430739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250921964671682094896222395802692994906130016343531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (184831585827813481041 : Int) * (52538713376596086995488340 : Int) * (250921964671682094896222395802692994906130016343531 : Int) = (1078979301194356874874372854041485955236284660 : Int) * 4776095444756694243105361 * 472833449030912730067430739 := rfl
  have hBridge23 : ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH4) = N3.frac (1078979301194356874874372854041485955236284660) (250921964671682094896222395802692994906130016343531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250921964671682094896222395802692994906130016343531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (250921964671682094896222395802692994906130016343531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250921964671682094896222395802692994906130016343531 + (1078979301194356874874372854041485955236284660 : Int) * 7) * (250921964671682094896222395802692994906130016343531 : Int) = (35847073932398636484906645201810183615402381476593 : Int) * 7 * 250921964671682094896222395802692994906130016343531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH4)) = N3.frac (35847073932398636484906645201810183615402381476593) (250921964671682094896222395802692994906130016343531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (250921964671682094896222395802692994906130016343531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (250921964671682094896222395802692994906130016343531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35847073932398636484906645201810183615402381476593 : Int) * 250921964671682094896222395802692994906130016343531 = (35847073932398636484906645201810183615402381476593 : Int) * 250921964671682094896222395802692994906130016343531 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH4)) = q11EdgeS001G008082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 3 2 q11EdgeS001G008082P06LogH4 q11EdgeS001G008082P06LogH3 q11EdgeS001G008082P06LogH4_exact hBridge32
theorem q11EdgeS001G008082P06LogH2_exact : hsum (q11EdgeS001G008082P06LogY ^ 2) 2 4 = q11EdgeS001G008082P06LogH2 := by
  have hBridge1 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt2 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge6 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge8 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P06LogH2 = N3.frac (1198460380815432075955424338496876681149444817019219808149434406988957636256) (5992136262289105076929860264289655012269044098580241966928572913220018848455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P06LogH3 = N3.frac (35847073932398636484906645201810183615402381476593) (250921964671682094896222395802692994906130016343531) := rfl
  have hInt19 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (250921964671682094896222395802692994906130016343531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1198427252457821015385972052857931002453808819716048393385714582644003769691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (184831585827813481041 : Int) * (35847073932398636484906645201810183615402381476593 : Int) * (1198427252457821015385972052857931002453808819716048393385714582644003769691 : Int) = (6625671522212113890457127789135739127199460634282952743964868990773313 : Int) * 4776095444756694243105361 * 250921964671682094896222395802692994906130016343531 := rfl
  have hBridge23 : ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH3) = N3.frac (6625671522212113890457127789135739127199460634282952743964868990773313) (1198427252457821015385972052857931002453808819716048393385714582644003769691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1198427252457821015385972052857931002453808819716048393385714582644003769691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5992136262289105076929860264289655012269044098580241966928572913220018848455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1198427252457821015385972052857931002453808819716048393385714582644003769691 + (6625671522212113890457127789135739127199460634282952743964868990773313 : Int) * 5) * (5992136262289105076929860264289655012269044098580241966928572913220018848455 : Int) = (1198460380815432075955424338496876681149444817019219808149434406988957636256 : Int) * 5 * 1198427252457821015385972052857931002453808819716048393385714582644003769691 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH3)) = N3.frac (1198460380815432075955424338496876681149444817019219808149434406988957636256) (5992136262289105076929860264289655012269044098580241966928572913220018848455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5992136262289105076929860264289655012269044098580241966928572913220018848455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5992136262289105076929860264289655012269044098580241966928572913220018848455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1198460380815432075955424338496876681149444817019219808149434406988957636256 : Int) * 5992136262289105076929860264289655012269044098580241966928572913220018848455 = (1198460380815432075955424338496876681149444817019219808149434406988957636256 : Int) * 5992136262289105076929860264289655012269044098580241966928572913220018848455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH3)) = q11EdgeS001G008082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 2 3 q11EdgeS001G008082P06LogH3 q11EdgeS001G008082P06LogH2 q11EdgeS001G008082P06LogH3_exact hBridge32
theorem q11EdgeS001G008082P06LogH1_exact : hsum (q11EdgeS001G008082P06LogY ^ 2) 1 5 = q11EdgeS001G008082P06LogH1 := by
  have hBridge1 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt2 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge6 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge8 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P06LogH1 = N3.frac (28619679246678612547027390078268680286739164418105067259856802703971550063999455794224793825747734743) (85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P06LogH2 = N3.frac (1198460380815432075955424338496876681149444817019219808149434406988957636256) (5992136262289105076929860264289655012269044098580241966928572913220018848455) := rfl
  have hInt19 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5992136262289105076929860264289655012269044098580241966928572913220018848455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28619014706680398782339016397896396977222793061010082904921628089444299781216940164707162350457067255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (184831585827813481041 : Int) * (1198460380815432075955424338496876681149444817019219808149434406988957636256 : Int) * (28619014706680398782339016397896396977222793061010082904921628089444299781216940164707162350457067255 : Int) = (221513332737921562791226790761103172123785698328118311724871509083427594171876505877158430222496 : Int) * 4776095444756694243105361 * 5992136262289105076929860264289655012269044098580241966928572913220018848455 := rfl
  have hBridge23 : ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH2) = N3.frac (221513332737921562791226790761103172123785698328118311724871509083427594171876505877158430222496) (28619014706680398782339016397896396977222793061010082904921628089444299781216940164707162350457067255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28619014706680398782339016397896396977222793061010082904921628089444299781216940164707162350457067255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28619014706680398782339016397896396977222793061010082904921628089444299781216940164707162350457067255 + (221513332737921562791226790761103172123785698328118311724871509083427594171876505877158430222496 : Int) * 3) * (85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765 : Int) = (28619679246678612547027390078268680286739164418105067259856802703971550063999455794224793825747734743 : Int) * 3 * 28619014706680398782339016397896396977222793061010082904921628089444299781216940164707162350457067255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH2)) = N3.frac (28619679246678612547027390078268680286739164418105067259856802703971550063999455794224793825747734743) (85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28619679246678612547027390078268680286739164418105067259856802703971550063999455794224793825747734743 : Int) * 85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765 = (28619679246678612547027390078268680286739164418105067259856802703971550063999455794224793825747734743 : Int) * 85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH2)) = q11EdgeS001G008082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 1 4 q11EdgeS001G008082P06LogH2 q11EdgeS001G008082P06LogH1 q11EdgeS001G008082P06LogH2_exact hBridge32
theorem q11EdgeS001G008082P06LogH0_exact : hsum (q11EdgeS001G008082P06LogY ^ 2) 0 6 = q11EdgeS001G008082P06LogH0 := by
  have hBridge1 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt2 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge6 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge8 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P06LogH0 = N3.frac (136688909047568108317073955904930469571382882666756131121157624674068697312108394700739410721586129128885899100904594403889876) (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P06LogH1 = N3.frac (28619679246678612547027390078268680286739164418105067259856802703971550063999455794224793825747734743) (85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765) := rfl
  have hInt19 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (184831585827813481041 : Int) * (28619679246678612547027390078268680286739164418105067259856802703971550063999455794224793825747734743 : Int) * (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 : Int) = (1763273567015656748712615445499505776906945305208201335303380203356948852931633715963999441619330527890337975774375835821 : Int) * 4776095444756694243105361 * 85857044120041196347017049193689190931668379183030248714764884268332899343650820494121487051371201765 := rfl
  have hBridge23 : ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH1) = N3.frac (1763273567015656748712615445499505776906945305208201335303380203356948852931633715963999441619330527890337975774375835821) (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 + (1763273567015656748712615445499505776906945305208201335303380203356948852931633715963999441619330527890337975774375835821 : Int) * 1) * (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 : Int) = (136688909047568108317073955904930469571382882666756131121157624674068697312108394700739410721586129128885899100904594403889876 : Int) * 1 * 136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH1)) = N3.frac (136688909047568108317073955904930469571382882666756131121157624674068697312108394700739410721586129128885899100904594403889876) (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136688909047568108317073955904930469571382882666756131121157624674068697312108394700739410721586129128885899100904594403889876 : Int) * 136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 = (136688909047568108317073955904930469571382882666756131121157624674068697312108394700739410721586129128885899100904594403889876 : Int) * 136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P06LogY ^ 2) * q11EdgeS001G008082P06LogH1)) = q11EdgeS001G008082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 0 5 q11EdgeS001G008082P06LogH1 q11EdgeS001G008082P06LogH0 q11EdgeS001G008082P06LogH1_exact hBridge32
theorem q11EdgeS001G008082P06LogP0_exact : (q11EdgeS001G008082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P06LogP0 := by
  have hBridge1 : q11EdgeS001G008082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082P06LogP1_exact : (q11EdgeS001G008082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P06LogP1 := by
  have hBridge1 : q11EdgeS001G008082P06LogP1 = N3.frac (184831585827813481041) (4776095444756694243105361) := rfl
  have hBridge2 : q11EdgeS001G008082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt4 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge8 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge10 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (184831585827813481041 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 1 * 4776095444756694243105361 := rfl
  have hBridge15 : (q11EdgeS001G008082P06LogP0 * (q11EdgeS001G008082P06LogY ^ 2)) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184831585827813481041 : Int) * 4776095444756694243105361 = (184831585827813481041 : Int) * 4776095444756694243105361 := rfl
  have hBridge19 : (q11EdgeS001G008082P06LogP0 * (q11EdgeS001G008082P06LogY ^ 2)) = q11EdgeS001G008082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 0 q11EdgeS001G008082P06LogP0 q11EdgeS001G008082P06LogP1 q11EdgeS001G008082P06LogP0_exact hBridge19
theorem q11EdgeS001G008082P06LogP2_exact : (q11EdgeS001G008082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P06LogP2 := by
  have hBridge1 : q11EdgeS001G008082P06LogP2 = N3.frac (34162715119624381255626119363218066443681) (22811087697425644990565672345699363173284546940321) := rfl
  have hBridge2 : q11EdgeS001G008082P06LogP1 = N3.frac (184831585827813481041) (4776095444756694243105361) := rfl
  have hBridge3 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt4 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge8 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge10 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge9.trans hBridge8
  have hInt11 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22811087697425644990565672345699363173284546940321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (184831585827813481041 : Int) * (184831585827813481041 : Int) * (22811087697425644990565672345699363173284546940321 : Int) = (34162715119624381255626119363218066443681 : Int) * 4776095444756694243105361 * 4776095444756694243105361 := rfl
  have hBridge15 : (q11EdgeS001G008082P06LogP1 * (q11EdgeS001G008082P06LogY ^ 2)) = N3.frac (34162715119624381255626119363218066443681) (22811087697425644990565672345699363173284546940321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22811087697425644990565672345699363173284546940321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22811087697425644990565672345699363173284546940321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34162715119624381255626119363218066443681 : Int) * 22811087697425644990565672345699363173284546940321 = (34162715119624381255626119363218066443681 : Int) * 22811087697425644990565672345699363173284546940321 := rfl
  have hBridge19 : (q11EdgeS001G008082P06LogP1 * (q11EdgeS001G008082P06LogY ^ 2)) = q11EdgeS001G008082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 1 q11EdgeS001G008082P06LogP1 q11EdgeS001G008082P06LogP2 q11EdgeS001G008082P06LogP1_exact hBridge19
theorem q11EdgeS001G008082P06LogP3_exact : (q11EdgeS001G008082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P06LogP3 := by
  have hBridge1 : q11EdgeS001G008082P06LogP3 = N3.frac (6314348811743995117109927588898394257488594303109799787751921) (108947932041620092307815641168902818404891710883277126671428598422182160881) := rfl
  have hBridge2 : q11EdgeS001G008082P06LogP2 = N3.frac (34162715119624381255626119363218066443681) (22811087697425644990565672345699363173284546940321) := rfl
  have hBridge3 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt4 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge8 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge10 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge9.trans hBridge8
  have hInt11 : (22811087697425644990565672345699363173284546940321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108947932041620092307815641168902818404891710883277126671428598422182160881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34162715119624381255626119363218066443681 : Int) * (184831585827813481041 : Int) * (108947932041620092307815641168902818404891710883277126671428598422182160881 : Int) = (6314348811743995117109927588898394257488594303109799787751921 : Int) * 22811087697425644990565672345699363173284546940321 * 4776095444756694243105361 := rfl
  have hBridge15 : (q11EdgeS001G008082P06LogP2 * (q11EdgeS001G008082P06LogY ^ 2)) = N3.frac (6314348811743995117109927588898394257488594303109799787751921) (108947932041620092307815641168902818404891710883277126671428598422182160881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108947932041620092307815641168902818404891710883277126671428598422182160881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108947932041620092307815641168902818404891710883277126671428598422182160881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6314348811743995117109927588898394257488594303109799787751921 : Int) * 108947932041620092307815641168902818404891710883277126671428598422182160881 = (6314348811743995117109927588898394257488594303109799787751921 : Int) * 108947932041620092307815641168902818404891710883277126671428598422182160881 := rfl
  have hBridge19 : (q11EdgeS001G008082P06LogP2 * (q11EdgeS001G008082P06LogY ^ 2)) = q11EdgeS001G008082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 2 q11EdgeS001G008082P06LogP2 q11EdgeS001G008082P06LogP3 q11EdgeS001G008082P06LogP2_exact hBridge19
theorem q11EdgeS001G008082P06LogP4_exact : (q11EdgeS001G008082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P06LogP4 := by
  have hBridge1 : q11EdgeS001G008082P06LogP4 = N3.frac (1167091104344612302084587115514594231391938741212632456213975999164265678744829761) (520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041) := rfl
  have hBridge2 : q11EdgeS001G008082P06LogP3 = N3.frac (6314348811743995117109927588898394257488594303109799787751921) (108947932041620092307815641168902818404891710883277126671428598422182160881) := rfl
  have hBridge3 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt4 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge8 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge10 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge9.trans hBridge8
  have hInt11 : (108947932041620092307815641168902818404891710883277126671428598422182160881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6314348811743995117109927588898394257488594303109799787751921 : Int) * (184831585827813481041 : Int) * (520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041 : Int) = (1167091104344612302084587115514594231391938741212632456213975999164265678744829761 : Int) * 108947932041620092307815641168902818404891710883277126671428598422182160881 * 4776095444756694243105361 := rfl
  have hBridge15 : (q11EdgeS001G008082P06LogP3 * (q11EdgeS001G008082P06LogY ^ 2)) = N3.frac (1167091104344612302084587115514594231391938741212632456213975999164265678744829761) (520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1167091104344612302084587115514594231391938741212632456213975999164265678744829761 : Int) * 520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041 = (1167091104344612302084587115514594231391938741212632456213975999164265678744829761 : Int) * 520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041 := rfl
  have hBridge19 : (q11EdgeS001G008082P06LogP3 * (q11EdgeS001G008082P06LogY ^ 2)) = q11EdgeS001G008082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 3 q11EdgeS001G008082P06LogP3 q11EdgeS001G008082P06LogP4 q11EdgeS001G008082P06LogP3_exact hBridge19
theorem q11EdgeS001G008082P06LogP5_exact : (q11EdgeS001G008082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P06LogP5 := by
  have hBridge1 : q11EdgeS001G008082P06LogP5 = N3.frac (215715299621548827784291509293335263347382222488414327093529206219279384186904573577121313034346061201) (2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801) := rfl
  have hBridge2 : q11EdgeS001G008082P06LogP4 = N3.frac (1167091104344612302084587115514594231391938741212632456213975999164265678744829761) (520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041) := rfl
  have hBridge3 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt4 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge8 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge10 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge9.trans hBridge8
  have hInt11 : (520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1167091104344612302084587115514594231391938741212632456213975999164265678744829761 : Int) * (184831585827813481041 : Int) * (2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801 : Int) = (215715299621548827784291509293335263347382222488414327093529206219279384186904573577121313034346061201 : Int) * 520345721939643614224345752689025399585868964745637870998575056171714541476671639358312042735583041 * 4776095444756694243105361 := rfl
  have hBridge15 : (q11EdgeS001G008082P06LogP4 * (q11EdgeS001G008082P06LogY ^ 2)) = N3.frac (215715299621548827784291509293335263347382222488414327093529206219279384186904573577121313034346061201) (2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215715299621548827784291509293335263347382222488414327093529206219279384186904573577121313034346061201 : Int) * 2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801 = (215715299621548827784291509293335263347382222488414327093529206219279384186904573577121313034346061201 : Int) * 2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801 := rfl
  have hBridge19 : (q11EdgeS001G008082P06LogP4 * (q11EdgeS001G008082P06LogY ^ 2)) = q11EdgeS001G008082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 4 q11EdgeS001G008082P06LogP4 q11EdgeS001G008082P06LogP5 q11EdgeS001G008082P06LogP4_exact hBridge19
theorem q11EdgeS001G008082P06LogP6_exact : (q11EdgeS001G008082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P06LogP6 := by
  have hBridge1 : q11EdgeS001G008082P06LogP6 = N3.frac (39871000916372803087779282788796760026904728116031199846298863832893278323472722368296736444779845549202492900847039190241) (11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161) := rfl
  have hBridge2 : q11EdgeS001G008082P06LogP5 = N3.frac (215715299621548827784291509293335263347382222488414327093529206219279384186904573577121313034346061201) (2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801) := rfl
  have hBridge3 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hInt4 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge8 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge10 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge9.trans hBridge8
  have hInt11 : (2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215715299621548827784291509293335263347382222488414327093529206219279384186904573577121313034346061201 : Int) * (184831585827813481041 : Int) * (11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161 : Int) = (39871000916372803087779282788796760026904728116031199846298863832893278323472722368296736444779845549202492900847039190241 : Int) * 2485220832254565321096822605263363092101926831299107689451314932615733461150099328491335394948081996333781977507796727782801 * 4776095444756694243105361 := rfl
  have hBridge15 : (q11EdgeS001G008082P06LogP5 * (q11EdgeS001G008082P06LogY ^ 2)) = N3.frac (39871000916372803087779282788796760026904728116031199846298863832893278323472722368296736444779845549202492900847039190241) (11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39871000916372803087779282788796760026904728116031199846298863832893278323472722368296736444779845549202492900847039190241 : Int) * 11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161 = (39871000916372803087779282788796760026904728116031199846298863832893278323472722368296736444779845549202492900847039190241 : Int) * 11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161 := rfl
  have hBridge19 : (q11EdgeS001G008082P06LogP5 * (q11EdgeS001G008082P06LogY ^ 2)) = q11EdgeS001G008082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06LogY ^ 2) 5 q11EdgeS001G008082P06LogP5 q11EdgeS001G008082P06LogP6 q11EdgeS001G008082P06LogP5_exact hBridge19
def q11EdgeS001G008082P06LogPositive : QI := ⟨((374221677847 : Rat) / 549755813888), ((46777709731 : Rat) / 68719476736)⟩
theorem q11EdgeS001G008082P06LogPositive_exact : logPos q11EdgeS001G008082P06LogArgument q11EdgeS001G008082P06LogK = q11EdgeS001G008082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082P06LogArgument q11EdgeS001G008082P06LogK q11EdgeS001G008082P06LogDown q11EdgeS001G008082P06LogUp q11EdgeS001G008082P06LogY q11EdgeS001G008082P06LogH0 q11EdgeS001G008082P06LogP6 q11EdgeS001G008082P06LogPositive
    q11EdgeS001G008082P06LogDown_exact q11EdgeS001G008082P06LogUp_exact q11EdgeS001G008082P06LogY_exact q11EdgeS001G008082P06LogH0_exact q11EdgeS001G008082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P06LogDown = N3.frac (1085916349705) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P06LogUp = N3.frac (542958174853) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G008082P06LogY = N3.frac (-13595278071) (2185427977481) := rfl
  have hBridge7 : q11EdgeS001G008082P06LogH0 = N3.frac (136688909047568108317073955904930469571382882666756131121157624674068697312108394700739410721586129128885899100904594403889876) (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055) := rfl
  have hBridge8 : q11EdgeS001G008082P06LogP6 = N3.frac (39871000916372803087779282788796760026904728116031199846298863832893278323472722368296736444779845549202492900847039190241) (11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1085916349705 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085916349704 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185427977481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185427977480 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13595278071 : Int) * 1 < (0 : Int) * 2185427977481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13595278070 rfl
  have hBridge16 : q11EdgeS001G008082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G008082P06LogY) = N3.frac (13595278071) (2185427977481) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13595278071) (2185427977481))
  have hInt18 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13595278071 : Int) * (136688909047568108317073955904930469571382882666756131121157624674068697312108394700739410721586129128885899100904594403889876 : Int) * (298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455 : Int) = (-1858323727723316198882068267599522173743554473864115630136274898865814682914843901249975118068642187683716796707646848562353348281709196 : Int) * 2185427977481 * 136687145774001092660325243289484970065605975721450922919822321293865340363255463067023446722144509798358008762928820028054055 := rfl
  have hBridge22 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogH0) = N3.frac (-1858323727723316198882068267599522173743554473864115630136274898865814682914843901249975118068642187683716796707646848562353348281709196) (298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1858323727723316198882068267599522173743554473864115630136274898865814682914843901249975118068642187683716796707646848562353348281709196 : Int) * (298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455 : Int) = (-3716647455446632397764136535199044347487108947728231260272549797731629365829687802499950236137284375367433593415293697124706696563418392 : Int) * 1 * 298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogH0)) = N3.frac (-3716647455446632397764136535199044347487108947728231260272549797731629365829687802499950236137284375367433593415293697124706696563418392) (298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25940269336796711107013513566618011967591329380808212114086096427335447990474178902449772548907114540965969997065085692905105040155122048149231019069130477150441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13595278071 : Int) * (39871000916372803087779282788796760026904728116031199846298863832893278323472722368296736444779845549202492900847039190241 : Int) * (25940269336796711107013513566618011967591329380808212114086096427335447990474178902449772548907114540965969997065085692905105040155122048149231019069130477150441 : Int) = (542057344427184074680086771386636316069627220162096114822205513979548995274408346980375806608581936617839603273418929228361064505111 : Int) * 2185427977481 * 11869651896145469974903475168923144252096895799714384838052010221992518710075878836844996987235270023316721325129143222054572952118326642150566696161 := rfl
  have hBridge32 : ((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) = N3.frac (542057344427184074680086771386636316069627220162096114822205513979548995274408346980375806608581936617839603273418929228361064505111) (25940269336796711107013513566618011967591329380808212114086096427335447990474178902449772548907114540965969997065085692905105040155122048149231019069130477150441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185427977481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13595278071 : Int) * (-13595278071 : Int) * (4776095444756694243105361 : Int) = (184831585827813481041 : Int) * 2185427977481 * 2185427977481 := rfl
  have hBridge37 : (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) = N3.frac (184831585827813481041) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G008082P06LogY ^ 2) = (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogY) := pow_two q11EdgeS001G008082P06LogY
  have hBridge39 : (q11EdgeS001G008082P06LogY ^ 2) = N3.frac (184831585827813481041) (4776095444756694243105361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4776095444756694243105361 - (184831585827813481041 : Int) * 1) * (4776095444756694243105361 : Int) = (4775910613170866429624320 : Int) * 1 * 4776095444756694243105361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2)) = N3.frac (4775910613170866429624320) (4776095444756694243105361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25940269336796711107013513566618011967591329380808212114086096427335447990474178902449772548907114540965969997065085692905105040155122048149231019069130477150441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4776095444756694243105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25939265466339393437756388188317407054441971396202289233344527137828991747071747448554479195036953659630957409295949031271214144912472060929511478986119493713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4775910613170866429624320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (542057344427184074680086771386636316069627220162096114822205513979548995274408346980375806608581936617839603273418929228361064505111 : Int) * 4776095444756694243105361 * (25939265466339393437756388188317407054441971396202289233344527137828991747071747448554479195036953659630957409295949031271214144912472060929511478986119493713920 : Int) = (542057344427184074680086771386636316069627220162096114822205513979548995274408346980375806608581936617839603273418929228361064505111 : Int) * 25940269336796711107013513566618011967591329380808212114086096427335447990474178902449772548907114540965969997065085692905105040155122048149231019069130477150441 * (4775910613170866429624320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) / ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2))) = N3.frac (542057344427184074680086771386636316069627220162096114822205513979548995274408346980375806608581936617839603273418929228361064505111) (25939265466339393437756388188317407054441971396202289233344527137828991747071747448554479195036953659630957409295949031271214144912472060929511478986119493713920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25939265466339393437756388188317407054441971396202289233344527137828991747071747448554479195036953659630957409295949031271214144912472060929511478986119493713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (542057344427184074680086771386636316069627220162096114822205513979548995274408346980375806608581936617839603273418929228361064505111 : Int) * (12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 : Int) = (542057344427184074680086771386636316069627220162096114822205513979548995274408346980375806608581936617839603273418929228361064505111 : Int) * 1 * 25939265466339393437756388188317407054441971396202289233344527137828991747071747448554479195036953659630957409295949031271214144912472060929511478986119493713920 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) / ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2)))) = N3.frac (542057344427184074680086771386636316069627220162096114822205513979548995274408346980375806608581936617839603273418929228361064505111) (12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G008082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G008082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G008082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G008082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((542958174853 : Int) * 1099511627776 - (1085916349705 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G008082P06LogUp - q11EdgeS001G008082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085916349705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1085916349705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1085916349705 : Int) = (1 : Int) * 1099511627776 * (1085916349705 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G008082P06LogUp - q11EdgeS001G008082P06LogDown) / q11EdgeS001G008082P06LogDown) = N3.frac (1) (1085916349705) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2593926546633939343775638818831740705444197139620228923334452713782899174707174744855447919503695365963095740929594903127121414491247206092951147898611949371392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3716647455446632397764136535199044347487108947728231260272549797731629365829687802499950236137284375367433593415293697124706696563418392 : Int) * 12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 - (542057344427184074680086771386636316069627220162096114822205513979548995274408346980375806608581936617839603273418929228361064505111 : Int) * 298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455) * (2593926546633939343775638818831740705444197139620228923334452713782899174707174744855447919503695365963095740929594903127121414491247206092951147898611949371392 : Int) = (-32273410959785575644501558592964689065857438095409621026617187300711119496282676830344420045751120930699224559287136606881477479357634996166093215622095698283 : Int) * 298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455 * 12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) / ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2))))) = N3.frac (-32273410959785575644501558592964689065857438095409621026617187300711119496282676830344420045751120930699224559287136606881477479357634996166093215622095698283) (2593926546633939343775638818831740705444197139620228923334452713782899174707174744855447919503695365963095740929594903127121414491247206092951147898611949371392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G008082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2593926546633939343775638818831740705444197139620228923334452713782899174707174744855447919503695365963095740929594903127121414491247206092951147898611949371392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1236880563084573432815379533210630753252123422441591703097559315577935778955066082408641776801917727452800627198026134074745852704642870947337697934442496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32273410959785575644501558592964689065857438095409621026617187300711119496282676830344420045751120930699224559287136606881477479357634996166093215622095698283 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2593926546633939343775638818831740705444197139620228923334452713782899174707174744855447919503695365963095740929594903127121414491247206092951147898611949371392) * (1236880563084573432815379533210630753252123422441591703097559315577935778955066082408641776801917727452800627198026134074745852704642870947337697934442496000000000000000000000 : Int) = (841951113423883903286239856273101466580187755759755683855481311059062705932542630328250749527489726920277682831376478145634079807683773952422112122544289157654635815686050457 : Int) * 2593926546633939343775638818831740705444197139620228923334452713782899174707174744855447919503695365963095740929594903127121414491247206092951147898611949371392 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) / ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2))))) + ((q11EdgeS001G008082P06LogK : Rat) * L2.lo)) = N3.frac (841951113423883903286239856273101466580187755759755683855481311059062705932542630328250749527489726920277682831376478145634079807683773952422112122544289157654635815686050457) (1236880563084573432815379533210630753252123422441591703097559315577935778955066082408641776801917727452800627198026134074745852704642870947337697934442496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3716647455446632397764136535199044347487108947728231260272549797731629365829687802499950236137284375367433593415293697124706696563418392 : Int) * 12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 + (542057344427184074680086771386636316069627220162096114822205513979548995274408346980375806608581936617839603273418929228361064505111 : Int) * 298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455) * (12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 : Int) = (-161367054798927878222507791880708756474919041116874562359813304364301157157221154507311072269657614104679428835684069817243514161108968433992607621388349481193 : Int) * 298719912536525824245738670173788405524625095401598080303468122749130689842835060499489144316781835023633730225526005963876019098790735455 * 12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) / ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2))))) = N3.frac (-161367054798927878222507791880708756474919041116874562359813304364301157157221154507311072269657614104679428835684069817243514161108968433992607621388349481193) (12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085916349705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1179057521197245156261654008559882138838271427100104056061114869901317806685079429479749054319861529983225336786179501421418824768748730042250521772096340623360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-161367054798927878222507791880708756474919041116874562359813304364301157157221154507311072269657614104679428835684069817243514161108968433992607621388349481193 : Int) * 1085916349705 + (1 : Int) * 12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960) * (1179057521197245156261654008559882138838271427100104056061114869901317806685079429479749054319861529983225336786179501421418824768748730042250521772096340623360 : Int) = (-14669732253362216971361403036850243274003246149246526727265175115081318420236555663051243373339198807254539233588787139912428724057307194450361796677237569371 : Int) * 12969632733169696718878194094158703527220985698101144616672263568914495873535873724277239597518476829815478704647974515635607072456236030464755739493059746856960 * 1085916349705 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) / ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2))))) + ((q11EdgeS001G008082P06LogUp - q11EdgeS001G008082P06LogDown) / q11EdgeS001G008082P06LogDown)) = N3.frac (-14669732253362216971361403036850243274003246149246526727265175115081318420236555663051243373339198807254539233588787139912428724057307194450361796677237569371) (1179057521197245156261654008559882138838271427100104056061114869901317806685079429479749054319861529983225336786179501421418824768748730042250521772096340623360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G008082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1179057521197245156261654008559882138838271427100104056061114869901317806685079429479749054319861529983225336786179501421418824768748730042250521772096340623360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (112443687553143039346852684837330068477465765676508336645232665052539616268642371128058343345628884313890966108911466734067804791331170086121608903131136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14669732253362216971361403036850243274003246149246526727265175115081318420236555663051243373339198807254539233588787139912428724057307194450361796677237569371 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1179057521197245156261654008559882138838271427100104056061114869901317806685079429479749054319861529983225336786179501421418824768748730042250521772096340623360) * (112443687553143039346852684837330068477465765676508336645232665052539616268642371128058343345628884313890966108911466734067804791331170086121608903131136000000000000000000000 : Int) = (76541010311365720309112067028452066076816205447499628710355253290579012080406724295337256504066909187052851125113848953295188893587146931707744423235174584272275662770541973 : Int) * 1179057521197245156261654008559882138838271427100104056061114869901317806685079429479749054319861529983225336786179501421418824768748730042250521772096340623360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) / ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2))))) + ((q11EdgeS001G008082P06LogUp - q11EdgeS001G008082P06LogDown) / q11EdgeS001G008082P06LogDown)) + ((q11EdgeS001G008082P06LogK : Rat) * L2.hi)) = N3.frac (76541010311365720309112067028452066076816205447499628710355253290579012080406724295337256504066909187052851125113848953295188893587146931707744423235174584272275662770541973) (112443687553143039346852684837330068477465765676508336645232665052539616268642371128058343345628884313890966108911466734067804791331170086121608903131136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1236880563084573432815379533210630753252123422441591703097559315577935778955066082408641776801917727452800627198026134074745852704642870947337697934442496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748443355694 : Int) * 1236880563084573432815379533210630753252123422441591703097559315577935778955066082408641776801917727452800627198026134074745852704642870947337697934442496000000000000000000000 ≤ (841951113423883903286239856273101466580187755759755683855481311059062705932542630328250749527489726920277682831376478145634079807683773952422112122544289157654635815686050457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 807795597394424224834279645220945443872450567042471450136442889989675963281413197276425035951634013413635572571473258533923145010858280231579631068504292137438852152538693632 rfl
  have hInt115 : (841951113423883903286239856273101466580187755759755683855481311059062705932542630328250749527489726920277682831376478145634079807683773952422112122544289157654635815686050457 : Int) * 1099511627776 < ((748443355694 : Int)+1) * 1236880563084573432815379533210630753252123422441591703097559315577935778955066082408641776801917727452800627198026134074745852704642870947337697934442496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429084965690149207981099887989685309379672855399120252961116425588259815673652885132216740850283714039165054626552875540822707693784590715758066865938203862561147847461306367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) / ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2))))) + ((q11EdgeS001G008082P06LogK : Rat) * L2.lo))) = N3.frac (748443355694) 1099511627776 := root129_rdn_cert (748443355694 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (112443687553143039346852684837330068477465765676508336645232665052539616268642371128058343345628884313890966108911466734067804791331170086121608903131136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748443355696 : Int)-1) * 112443687553143039346852684837330068477465765676508336645232665052539616268642371128058343345628884313890966108911466734067804791331170086121608903131136000000000000000000000 < (76541010311365720309112067028452066076816205447499628710355253290579012080406724295337256504066909187052851125113848953295188893587146931707744423235174584272275662770541973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74843717628706227185788822111879154747503963077653616806606016039654777156744402339695098266146827816506089848116943731300185286006862984837462735334382360627846714960642047 rfl
  have hInt119 : (76541010311365720309112067028452066076816205447499628710355253290579012080406724295337256504066909187052851125113848953295188893587146931707744423235174584272275662770541973 : Int) * 1099511627776 ≤ (748443355696 : Int) * 112443687553143039346852684837330068477465765676508336645232665052539616268642371128058343345628884313890966108911466734067804791331170086121608903131136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37599969924436812161063862725450913729961802598854719838626649012884839111897968788363245079482056497384876260794523002767619505324307101284146167796753639372153285039357952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) / ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2))))) + ((q11EdgeS001G008082P06LogUp - q11EdgeS001G008082P06LogDown) / q11EdgeS001G008082P06LogDown)) + ((q11EdgeS001G008082P06LogK : Rat) * L2.hi))) = N3.frac (748443355696) 1099511627776 := root129_rup_cert (748443355696 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G008082P06LogPositive.lo = N3.frac (374221677847) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G008082P06LogPositive.hi = N3.frac (46777709731) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748443355694 : Int) * 549755813888 = (374221677847 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) / ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2))))) + ((q11EdgeS001G008082P06LogK : Rat) * L2.lo))) = q11EdgeS001G008082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748443355696 : Int) * 68719476736 = (46777709731 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G008082P06LogY * q11EdgeS001G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P06LogY) * q11EdgeS001G008082P06LogP6) / ((1 : Rat) - (q11EdgeS001G008082P06LogY ^ 2))))) + ((q11EdgeS001G008082P06LogUp - q11EdgeS001G008082P06LogDown) / q11EdgeS001G008082P06LogDown)) + ((q11EdgeS001G008082P06LogK : Rat) * L2.hi))) = q11EdgeS001G008082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G008082P06LogValue : QI := ⟨((374221677847 : Rat) / 549755813888), ((46777709731 : Rat) / 68719476736)⟩
theorem q11EdgeS001G008082P06LogValue_exact : logI q11EdgeS001G008082P06LogArgument = q11EdgeS001G008082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082P06LogArgument q11EdgeS001G008082P06LogK q11EdgeS001G008082P06LogPositive q11EdgeS001G008082P06LogValue q11EdgeS001G008082P06LogK_exact q11EdgeS001G008082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P06LogArgument = N3.frac (3094915315378680877598088095420622322766401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (3094915315378680877598088095420622322766401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3094915315378680877598088095420622322766400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P06LogPositive.lo = N3.frac (374221677847) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G008082P06LogPositive.hi = N3.frac (46777709731) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G008082P06LogValue.lo = N3.frac (374221677847) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G008082P06LogValue.hi = N3.frac (46777709731) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374221677847 : Int) * 549755813888 = (374221677847 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G008082P06LogPositive.lo = q11EdgeS001G008082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46777709731 : Int) * 68719476736 = (46777709731 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G008082P06LogPositive.hi = q11EdgeS001G008082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082P06AtanMagnitude : Rat := ((1756008650557326518049 : Rat) / 106531378225000000000)
def q11EdgeS001G008082P06AtanReduced : Rat := ((106531378225000000000 : Rat) / 1756008650557326518049)
def q11EdgeS001G008082P06AtanRatio : Rat := ((106531378225000000000 : Rat) / 1756008650557326518049)
def q11EdgeS001G008082P06AtanDown : Rat := ((66703822355 : Rat) / 1099511627776)
def q11EdgeS001G008082P06AtanUp : Rat := ((16675955589 : Rat) / 274877906944)
def q11EdgeS001G008082P06AtanIndex : Nat := 0
theorem q11EdgeS001G008082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082P06AtanArgument = q11EdgeS001G008082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082P06AtanArgument = N3.frac (1756008650557326518049) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (1756008650557326518049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756008650557326518049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082P06AtanMagnitude = N3.frac (1756008650557326518049) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1756008650557326518049 : Int) * 106531378225000000000 = (1756008650557326518049 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082P06AtanArgument = q11EdgeS001G008082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082P06AtanMagnitude = q11EdgeS001G008082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G008082P06AtanMagnitude = N3.frac (1756008650557326518049) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (1756008650557326518049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1649477272332326518048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1756008650557326518049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1756008650557326518049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (1756008650557326518049 : Int) = (106531378225000000000 : Int) * 1 * (1756008650557326518049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082P06AtanMagnitude) = N3.frac (106531378225000000000) (1756008650557326518049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082P06AtanReduced = N3.frac (106531378225000000000) (1756008650557326518049) := rfl
  have hInt14 : (1756008650557326518049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1756008650557326518049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 1756008650557326518049 = (106531378225000000000 : Int) * 1756008650557326518049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082P06AtanMagnitude) = q11EdgeS001G008082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082P06AtanIndex_exact : atIdx q11EdgeS001G008082P06AtanReduced = q11EdgeS001G008082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G008082P06AtanReduced = N3.frac (106531378225000000000) (1756008650557326518049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1756008650557326518049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1756008650557326518048 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106531378225000000000 : Int) * 8 < (1 : Int) * 1756008650557326518049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 903757624757326518048 rfl
  have hBridge13 : q11EdgeS001G008082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082P06AtanIndex]
theorem q11EdgeS001G008082P06AtanRatio_exact : (q11EdgeS001G008082P06AtanReduced - (q11EdgeS001G008082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082P06AtanReduced * ((q11EdgeS001G008082P06AtanIndex : Rat) / 4)) = q11EdgeS001G008082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G008082P06AtanReduced = N3.frac (106531378225000000000) (1756008650557326518049) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1756008650557326518049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1756008650557326518049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 1 - (0 : Int) * 1756008650557326518049) * (1756008650557326518049 : Int) = (106531378225000000000 : Int) * 1756008650557326518049 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082P06AtanReduced - ((q11EdgeS001G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (106531378225000000000) (1756008650557326518049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1756008650557326518049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1756008650557326518049 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082P06AtanReduced * ((q11EdgeS001G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082P06AtanReduced * ((q11EdgeS001G008082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1756008650557326518049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1756008650557326518049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106531378225000000000 : Int) * 1 * (1756008650557326518049 : Int) = (106531378225000000000 : Int) * 1756008650557326518049 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P06AtanReduced - ((q11EdgeS001G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P06AtanReduced * ((q11EdgeS001G008082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106531378225000000000) (1756008650557326518049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082P06AtanRatio = N3.frac (106531378225000000000) (1756008650557326518049) := rfl
  have hInt35 : (1756008650557326518049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1756008650557326518049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106531378225000000000 : Int) * 1756008650557326518049 = (106531378225000000000 : Int) * 1756008650557326518049 := rfl
  have hBridge38 : ((q11EdgeS001G008082P06AtanReduced - ((q11EdgeS001G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P06AtanReduced * ((q11EdgeS001G008082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082P06AtanDown_exact : rdn q11EdgeS001G008082P06AtanRatio = q11EdgeS001G008082P06AtanDown := by
  have hBridge1 : q11EdgeS001G008082P06AtanRatio = N3.frac (106531378225000000000) (1756008650557326518049) := rfl
  have hInt2 : 0 < (1756008650557326518049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66703822355 : Int) * 1756008650557326518049 ≤ (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 771291773928802814605 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 < ((66703822355 : Int)+1) * 1756008650557326518049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984716876628523703443 rfl
  have hBridge5 : (rdn q11EdgeS001G008082P06AtanRatio) = N3.frac (66703822355) 1099511627776 := root129_rdn_cert (66703822355 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66703822355 : Int) * 1099511627776 = (66703822355 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082P06AtanRatio) = q11EdgeS001G008082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082P06AtanUp_exact : rup q11EdgeS001G008082P06AtanRatio = q11EdgeS001G008082P06AtanUp := by
  have hBridge1 : q11EdgeS001G008082P06AtanRatio = N3.frac (106531378225000000000) (1756008650557326518049) := rfl
  have hInt2 : 0 < (1756008650557326518049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66703822356 : Int)-1) * 1756008650557326518049 < (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771291773928802814604 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 ≤ (66703822356 : Int) * 1756008650557326518049 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 984716876628523703444 rfl
  have hBridge5 : (rup q11EdgeS001G008082P06AtanRatio) = N3.frac (66703822356) 1099511627776 := root129_rup_cert (66703822356 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P06AtanUp = N3.frac (16675955589) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66703822356 : Int) * 274877906944 = (16675955589 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082P06AtanRatio) = q11EdgeS001G008082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082P06AtanH0 : Rat := ((1787308609048423585759237166808941203362092164846315967506724225652971980951058925570518812529190372406636319526492806398793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G008082P06AtanH1 : Rat := ((492326270234562750467746645767152987461755117895415297517450348398987323383090671247427095791688991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G008082P06AtanH2 : Rat := ((1221215313858569989744783874875207002356614950566223394801713393357224084893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G008082P06AtanH3 : Rat := ((144275726744845217410244945444230273925601114513199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G008082P06AtanH4 : Rat := ((13258139416510014342053711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G008082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P06AtanP1 : Rat := ((4449399916767397746025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G008082P06AtanP2 : Rat := ((19797159619329725989993347968404250403300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G008082P06AtanP3 : Rat := ((88085480362476570465750198037178399334185701673270096845473765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G008082P06AtanP4 : Rat := ((391927528993219501269970932185893721308968399753320496542413381062328717963894125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G008082P06AtanP5 : Rat := ((1743842314881282715874715041773007538353774375941780500625541703192083222913968690749060621344004347666015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G008082P06AtanP6 : Rat := ((7759051850688245527848123645011803041564420191216330775522846544442688829472665780733897511455170141314279660476388360117431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G008082P06AtanH6_exact : hsum (-q11EdgeS001G008082P06AtanDown ^ 2) 6 0 = q11EdgeS001G008082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge8 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (-4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082P06AtanH5_exact : hsum (-q11EdgeS001G008082P06AtanDown ^ 2) 5 1 = q11EdgeS001G008082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge8 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (-4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4449399916767397746025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH6)) = q11EdgeS001G008082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P06AtanDown ^ 2) 5 0 q11EdgeS001G008082P06AtanH6 q11EdgeS001G008082P06AtanH5 q11EdgeS001G008082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_12b479f44469ed3b : q11EdgeS001G008082P06AtanH4 = N3.frac (13258139416510014342053711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanH4_exact : hsum (-q11EdgeS001G008082P06AtanDown ^ 2) 4 2 = q11EdgeS001G008082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge8 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (-4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P06AtanH4 = N3.frac (13258139416510014342053711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12b479f44469ed3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4449399916767397746025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4449399916767397746025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH5) = N3.frac (-4449399916767397746025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4449399916767397746025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13258139416510014342053711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH5)) = N3.frac (13258139416510014342053711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13258139416510014342053711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13258139416510014342053711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH5)) = q11EdgeS001G008082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P06AtanDown ^ 2) 4 1 q11EdgeS001G008082P06AtanH5 q11EdgeS001G008082P06AtanH4 q11EdgeS001G008082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5a7570287bd3d40f : q11EdgeS001G008082P06AtanH3 = N3.frac (144275726744845217410244945444230273925601114513199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanH3_exact : hsum (-q11EdgeS001G008082P06AtanDown ^ 2) 3 3 = q11EdgeS001G008082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge8 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (-4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P06AtanH3 = N3.frac (144275726744845217410244945444230273925601114513199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a7570287bd3d40f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P06AtanH4 = N3.frac (13258139416510014342053711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12b479f44469ed3b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4449399916767397746025 : Int) * (13258139416510014342053711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-58990764416310213131407570668820717190886748775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH4) = N3.frac (-58990764416310213131407570668820717190886748775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-58990764416310213131407570668820717190886748775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144275726744845217410244945444230273925601114513199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH4)) = N3.frac (144275726744845217410244945444230273925601114513199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144275726744845217410244945444230273925601114513199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144275726744845217410244945444230273925601114513199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH4)) = q11EdgeS001G008082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P06AtanDown ^ 2) 3 2 q11EdgeS001G008082P06AtanH4 q11EdgeS001G008082P06AtanH3 q11EdgeS001G008082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8a92fd5b49fe8c47 : q11EdgeS001G008082P06AtanH2 = N3.frac (1221215313858569989744783874875207002356614950566223394801713393357224084893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanH2_exact : hsum (-q11EdgeS001G008082P06AtanDown ^ 2) 2 4 = q11EdgeS001G008082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge8 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (-4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P06AtanH2 = N3.frac (1221215313858569989744783874875207002356614950566223394801713393357224084893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a92fd5b49fe8c47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P06AtanH3 = N3.frac (144275726744845217410244945444230273925601114513199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a7570287bd3d40f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4449399916767397746025 : Int) * (144275726744845217410244945444230273925601114513199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-641940406570070131288258627927105822366277993716108635311940827712283975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH3) = N3.frac (-641940406570070131288258627927105822366277993716108635311940827712283975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-641940406570070131288258627927105822366277993716108635311940827712283975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221215313858569989744783874875207002356614950566223394801713393357224084893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH3)) = N3.frac (1221215313858569989744783874875207002356614950566223394801713393357224084893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221215313858569989744783874875207002356614950566223394801713393357224084893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221215313858569989744783874875207002356614950566223394801713393357224084893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH3)) = q11EdgeS001G008082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P06AtanDown ^ 2) 2 3 q11EdgeS001G008082P06AtanH3 q11EdgeS001G008082P06AtanH2 q11EdgeS001G008082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3a0835487ab301c : q11EdgeS001G008082P06AtanH1 = N3.frac (492326270234562750467746645767152987461755117895415297517450348398987323383090671247427095791688991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanH1_exact : hsum (-q11EdgeS001G008082P06AtanDown ^ 2) 1 5 = q11EdgeS001G008082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge8 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (-4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P06AtanH1 = N3.frac (492326270234562750467746645767152987461755117895415297517450348398987323383090671247427095791688991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b3a0835487ab301c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P06AtanH2 = N3.frac (1221215313858569989744783874875207002356614950566223394801713393357224084893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a92fd5b49fe8c47
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4449399916767397746025 : Int) * (1221215313858569989744783874875207002356614950566223394801713393357224084893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1086735063167478565503368358013551011469626768971492340316263007945433272237295807877146290660065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH2) = N3.frac (-1086735063167478565503368358013551011469626768971492340316263007945433272237295807877146290660065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1086735063167478565503368358013551011469626768971492340316263007945433272237295807877146290660065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492326270234562750467746645767152987461755117895415297517450348398987323383090671247427095791688991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH2)) = N3.frac (492326270234562750467746645767152987461755117895415297517450348398987323383090671247427095791688991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492326270234562750467746645767152987461755117895415297517450348398987323383090671247427095791688991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492326270234562750467746645767152987461755117895415297517450348398987323383090671247427095791688991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH2)) = q11EdgeS001G008082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P06AtanDown ^ 2) 1 4 q11EdgeS001G008082P06AtanH2 q11EdgeS001G008082P06AtanH1 q11EdgeS001G008082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e367a14fcdda0f3e : q11EdgeS001G008082P06AtanH0 = N3.frac (1787308609048423585759237166808941203362092164846315967506724225652971980951058925570518812529190372406636319526492806398793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanH0_exact : hsum (-q11EdgeS001G008082P06AtanDown ^ 2) 0 6 = q11EdgeS001G008082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge8 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (-4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P06AtanH0 = N3.frac (1787308609048423585759237166808941203362092164846315967506724225652971980951058925570518812529190372406636319526492806398793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e367a14fcdda0f3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P06AtanH1 = N3.frac (492326270234562750467746645767152987461755117895415297517450348398987323383090671247427095791688991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b3a0835487ab301c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4449399916767397746025 : Int) * (492326270234562750467746645767152987461755117895415297517450348398987323383090671247427095791688991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2190556465804066872314819389146025548393949584335926884922708429696821106612022307825417293945144778444578650621206510775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH1) = N3.frac (-2190556465804066872314819389146025548393949584335926884922708429696821106612022307825417293945144778444578650621206510775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2190556465804066872314819389146025548393949584335926884922708429696821106612022307825417293945144778444578650621206510775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787308609048423585759237166808941203362092164846315967506724225652971980951058925570518812529190372406636319526492806398793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH1)) = N3.frac (1787308609048423585759237166808941203362092164846315967506724225652971980951058925570518812529190372406636319526492806398793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787308609048423585759237166808941203362092164846315967506724225652971980951058925570518812529190372406636319526492806398793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787308609048423585759237166808941203362092164846315967506724225652971980951058925570518812529190372406636319526492806398793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P06AtanDown ^ 2)) * q11EdgeS001G008082P06AtanH1)) = q11EdgeS001G008082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P06AtanDown ^ 2) 0 5 q11EdgeS001G008082P06AtanH1 q11EdgeS001G008082P06AtanH0 q11EdgeS001G008082P06AtanH1_exact hBridge33
theorem q11EdgeS001G008082P06AtanP0_exact : (q11EdgeS001G008082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G008082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2be4454647b2bd31 : q11EdgeS001G008082P06AtanP1 = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanP1_exact : (q11EdgeS001G008082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G008082P06AtanP1 = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2be4454647b2bd31
  have hBridge2 : q11EdgeS001G008082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge10 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4449399916767397746025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P06AtanP0 * (q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4449399916767397746025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4449399916767397746025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P06AtanP0 * (q11EdgeS001G008082P06AtanDown ^ 2)) = q11EdgeS001G008082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06AtanDown ^ 2) 0 q11EdgeS001G008082P06AtanP0 q11EdgeS001G008082P06AtanP1 q11EdgeS001G008082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_adb8bab418402ab4 : q11EdgeS001G008082P06AtanP2 = N3.frac (19797159619329725989993347968404250403300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanP2_exact : (q11EdgeS001G008082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G008082P06AtanP2 = N3.frac (19797159619329725989993347968404250403300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_adb8bab418402ab4
  have hBridge2 : q11EdgeS001G008082P06AtanP1 = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2be4454647b2bd31
  have hBridge3 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge10 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4449399916767397746025 : Int) * (4449399916767397746025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (19797159619329725989993347968404250403300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P06AtanP1 * (q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (19797159619329725989993347968404250403300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19797159619329725989993347968404250403300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (19797159619329725989993347968404250403300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P06AtanP1 * (q11EdgeS001G008082P06AtanDown ^ 2)) = q11EdgeS001G008082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06AtanDown ^ 2) 1 q11EdgeS001G008082P06AtanP1 q11EdgeS001G008082P06AtanP2 q11EdgeS001G008082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e040858968ac5bb5 : q11EdgeS001G008082P06AtanP3 = N3.frac (88085480362476570465750198037178399334185701673270096845473765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanP3_exact : (q11EdgeS001G008082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G008082P06AtanP3 = N3.frac (88085480362476570465750198037178399334185701673270096845473765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e040858968ac5bb5
  have hBridge2 : q11EdgeS001G008082P06AtanP2 = N3.frac (19797159619329725989993347968404250403300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_adb8bab418402ab4
  have hBridge3 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge10 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19797159619329725989993347968404250403300625 : Int) * (4449399916767397746025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (88085480362476570465750198037178399334185701673270096845473765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P06AtanP2 * (q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (88085480362476570465750198037178399334185701673270096845473765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88085480362476570465750198037178399334185701673270096845473765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (88085480362476570465750198037178399334185701673270096845473765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P06AtanP2 * (q11EdgeS001G008082P06AtanDown ^ 2)) = q11EdgeS001G008082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06AtanDown ^ 2) 2 q11EdgeS001G008082P06AtanP2 q11EdgeS001G008082P06AtanP3 q11EdgeS001G008082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_672153fdebd6b96d : q11EdgeS001G008082P06AtanP4 = N3.frac (391927528993219501269970932185893721308968399753320496542413381062328717963894125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanP4_exact : (q11EdgeS001G008082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G008082P06AtanP4 = N3.frac (391927528993219501269970932185893721308968399753320496542413381062328717963894125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_672153fdebd6b96d
  have hBridge2 : q11EdgeS001G008082P06AtanP3 = N3.frac (88085480362476570465750198037178399334185701673270096845473765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e040858968ac5bb5
  have hBridge3 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge10 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88085480362476570465750198037178399334185701673270096845473765625 : Int) * (4449399916767397746025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (391927528993219501269970932185893721308968399753320496542413381062328717963894125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P06AtanP3 * (q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (391927528993219501269970932185893721308968399753320496542413381062328717963894125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (391927528993219501269970932185893721308968399753320496542413381062328717963894125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (391927528993219501269970932185893721308968399753320496542413381062328717963894125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P06AtanP3 * (q11EdgeS001G008082P06AtanDown ^ 2)) = q11EdgeS001G008082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06AtanDown ^ 2) 3 q11EdgeS001G008082P06AtanP3 q11EdgeS001G008082P06AtanP4 q11EdgeS001G008082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dbe57c58fe503bfc : q11EdgeS001G008082P06AtanP5 = N3.frac (1743842314881282715874715041773007538353774375941780500625541703192083222913968690749060621344004347666015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanP5_exact : (q11EdgeS001G008082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G008082P06AtanP5 = N3.frac (1743842314881282715874715041773007538353774375941780500625541703192083222913968690749060621344004347666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbe57c58fe503bfc
  have hBridge2 : q11EdgeS001G008082P06AtanP4 = N3.frac (391927528993219501269970932185893721308968399753320496542413381062328717963894125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_672153fdebd6b96d
  have hBridge3 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge10 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (391927528993219501269970932185893721308968399753320496542413381062328717963894125390625 : Int) * (4449399916767397746025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1743842314881282715874715041773007538353774375941780500625541703192083222913968690749060621344004347666015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P06AtanP4 * (q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (1743842314881282715874715041773007538353774375941780500625541703192083222913968690749060621344004347666015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1743842314881282715874715041773007538353774375941780500625541703192083222913968690749060621344004347666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1743842314881282715874715041773007538353774375941780500625541703192083222913968690749060621344004347666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P06AtanP4 * (q11EdgeS001G008082P06AtanDown ^ 2)) = q11EdgeS001G008082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06AtanDown ^ 2) 4 q11EdgeS001G008082P06AtanP4 q11EdgeS001G008082P06AtanP5 q11EdgeS001G008082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_213a61a5cf50dc05 : q11EdgeS001G008082P06AtanP6 = N3.frac (7759051850688245527848123645011803041564420191216330775522846544442688829472665780733897511455170141314279660476388360117431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanP6_exact : (q11EdgeS001G008082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G008082P06AtanP6 = N3.frac (7759051850688245527848123645011803041564420191216330775522846544442688829472665780733897511455170141314279660476388360117431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_213a61a5cf50dc05
  have hBridge2 : q11EdgeS001G008082P06AtanP5 = N3.frac (1743842314881282715874715041773007538353774375941780500625541703192083222913968690749060621344004347666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbe57c58fe503bfc
  have hBridge3 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66703822355 : Int) * (66703822355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4449399916767397746025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P06AtanDown ^ 2) = (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanDown) := pow_two q11EdgeS001G008082P06AtanDown
  have hBridge10 : (q11EdgeS001G008082P06AtanDown ^ 2) = N3.frac (4449399916767397746025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1743842314881282715874715041773007538353774375941780500625541703192083222913968690749060621344004347666015625 : Int) * (4449399916767397746025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7759051850688245527848123645011803041564420191216330775522846544442688829472665780733897511455170141314279660476388360117431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P06AtanP5 * (q11EdgeS001G008082P06AtanDown ^ 2)) = N3.frac (7759051850688245527848123645011803041564420191216330775522846544442688829472665780733897511455170141314279660476388360117431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7759051850688245527848123645011803041564420191216330775522846544442688829472665780733897511455170141314279660476388360117431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7759051850688245527848123645011803041564420191216330775522846544442688829472665780733897511455170141314279660476388360117431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P06AtanP5 * (q11EdgeS001G008082P06AtanDown ^ 2)) = q11EdgeS001G008082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P06AtanDown ^ 2) 5 q11EdgeS001G008082P06AtanP5 q11EdgeS001G008082P06AtanP6 q11EdgeS001G008082P06AtanP5_exact hBridge19
def q11EdgeS001G008082P06AtanSeries : QI := ⟨((1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945 : Rat) / (9009 * 2 ^ 520)), ((1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G008082P06AtanShifted : QI := ⟨((1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945 : Rat) / (9009 * 2 ^ 520)), ((1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G008082P06AtanPositive : QI := ⟨((4453587429828915822250880847676280230438584794925794715269265950654769455651286119922188762450934581188923823233883864046204719691362711591266559581947990903007382048235843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4453587429831597988367631007835487604531473371166139245354927540694400469972641028430062573614525253404687391738004724283392762405243152109879682708382585107395304197148905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G008082P06AtanValue : QI := ⟨((830243328555 : Rat) / 549755813888), ((207560832139 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_3a6a66cfb478d929 : q11EdgeS001G008082P06AtanSeries.lo = N3.frac (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4708ac426bd7c096 : q11EdgeS001G008082P06AtanSeries.hi = N3.frac (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanSeries_exact : atser q11EdgeS001G008082P06AtanRatio = q11EdgeS001G008082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082P06AtanRatio q11EdgeS001G008082P06AtanDown q11EdgeS001G008082P06AtanUp q11EdgeS001G008082P06AtanH0 q11EdgeS001G008082P06AtanP6 q11EdgeS001G008082P06AtanSeries
    q11EdgeS001G008082P06AtanDown_exact q11EdgeS001G008082P06AtanUp_exact q11EdgeS001G008082P06AtanH0_exact q11EdgeS001G008082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P06AtanDown = N3.frac (66703822355) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P06AtanUp = N3.frac (16675955589) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G008082P06AtanH0 = N3.frac (1787308609048423585759237166808941203362092164846315967506724225652971980951058925570518812529190372406636319526492806398793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e367a14fcdda0f3e
  have hBridge7 : q11EdgeS001G008082P06AtanP6 = N3.frac (7759051850688245527848123645011803041564420191216330775522846544442688829472665780733897511455170141314279660476388360117431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_213a61a5cf50dc05
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (66703822355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66703822355 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (66703822355 : Int) * (1787308609048423585759237166808941203362092164846315967506724225652971980951058925570518812529190372406636319526492806398793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (119220315951528192457276263775137116254704924505046036172768485015930776895151878520393053896132662852988562880786193874210495558417515 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanH0) = N3.frac (119220315951528192457276263775137116254704924505046036172768485015930776895151878520393053896132662852988562880786193874210495558417515) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66703822355 : Int) * (7759051850688245527848123645011803041564420191216330775522846544442688829472665780733897511455170141314279660476388360117431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (517558416291542714176204445036942391962761765723469259425395338144430728159687586566361281130882246652527956697206723845262927095106201171875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanP6) = N3.frac (517558416291542714176204445036942391962761765723469259425395338144430728159687586566361281130882246652527956697206723845262927095106201171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (517558416291542714176204445036942391962761765723469259425395338144430728159687586566361281130882246652527956697206723845262927095106201171875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (517558416291542714176204445036942391962761765723469259425395338144430728159687586566361281130882246652527956697206723845262927095106201171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanP6) / (13 : Rat)) = N3.frac (517558416291542714176204445036942391962761765723469259425395338144430728159687586566361281130882246652527956697206723845262927095106201171875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((119220315951528192457276263775137116254704924505046036172768485015930776895151878520393053896132662852988562880786193874210495558417515 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (517558416291542714176204445036942391962761765723469259425395338144430728159687586566361281130882246652527956697206723845262927095106201171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanH0) - ((q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanP6) / (13 : Rat))) = N3.frac (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((119220315951528192457276263775137116254704924505046036172768485015930776895151878520393053896132662852988562880786193874210495558417515 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (517558416291542714176204445036942391962761765723469259425395338144430728159687586566361281130882246652527956697206723845262927095106201171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1873670736293411852671477972522627106179572350113377330478351622110286897793460521341125874201538527214918411113940665564996665843239525839064541648164954053695 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanH0) + ((q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanP6) / (13 : Rat))) = N3.frac (1873670736293411852671477972522627106179572350113377330478351622110286897793460521341125874201538527214918411113940665564996665843239525839064541648164954053695) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16675955589 : Int) * 1099511627776 - (66703822355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G008082P06AtanUp - q11EdgeS001G008082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1873670736293411852671477972522627106179572350113377330478351622110286897793460521341125874201538527214918411113940665564996665843239525839064541648164954053695 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanH0) + ((q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P06AtanUp - q11EdgeS001G008082P06AtanDown)) = N3.frac (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082P06AtanSeries.lo = N3.frac (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a6a66cfb478d929
  have hBridge52 : q11EdgeS001G008082P06AtanSeries.hi = N3.frac (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4708ac426bd7c096
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanH0) - ((q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanP6) / (13 : Rat))) = q11EdgeS001G008082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanH0) + ((q11EdgeS001G008082P06AtanDown * q11EdgeS001G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P06AtanUp - q11EdgeS001G008082P06AtanDown)) = q11EdgeS001G008082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ce5584d0523b93bc : q11EdgeS001G008082P06AtanShifted.lo = N3.frac (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73c2a180523b6bb6 : q11EdgeS001G008082P06AtanShifted.hi = N3.frac (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanShifted_exact : atanS q11EdgeS001G008082P06AtanReduced = q11EdgeS001G008082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082P06AtanReduced q11EdgeS001G008082P06AtanRatio q11EdgeS001G008082P06AtanIndex q11EdgeS001G008082P06AtanSeries q11EdgeS001G008082P06AtanShifted
    q11EdgeS001G008082P06AtanIndex_exact q11EdgeS001G008082P06AtanRatio_exact q11EdgeS001G008082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P06AtanSeries.lo = N3.frac (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a6a66cfb478d929
  have hBridge5 : q11EdgeS001G008082P06AtanSeries.hi = N3.frac (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4708ac426bd7c096
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082P06AtanSeries.lo) = N3.frac (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082P06AtanSeries.hi) = N3.frac (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082P06AtanShifted.lo = N3.frac (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce5584d0523b93bc
  have hBridge17 : q11EdgeS001G008082P06AtanShifted.hi = N3.frac (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73c2a180523b6bb6
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082P06AtanSeries.lo) = q11EdgeS001G008082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082P06AtanSeries.hi) = q11EdgeS001G008082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f2a3bcfb3c8c2761 : q11EdgeS001G008082P06AtanPositive.lo = N3.frac (4453587429828915822250880847676280230438584794925794715269265950654769455651286119922188762450934581188923823233883864046204719691362711591266559581947990903007382048235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99f9d3b258918507 : q11EdgeS001G008082P06AtanPositive.hi = N3.frac (4453587429831597988367631007835487604531473371166139245354927540694400469972641028430062573614525253404687391738004724283392762405243152109879682708382585107395304197148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P06AtanPositive_exact : atanP q11EdgeS001G008082P06AtanMagnitude = q11EdgeS001G008082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082P06AtanMagnitude q11EdgeS001G008082P06AtanReduced q11EdgeS001G008082P06AtanShifted q11EdgeS001G008082P06AtanPositive
    q11EdgeS001G008082P06AtanReduced_exact q11EdgeS001G008082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P06AtanMagnitude = N3.frac (1756008650557326518049) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (1756008650557326518049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1649477272332326518048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082P06AtanShifted.lo = N3.frac (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce5584d0523b93bc
  have hBridge24 : q11EdgeS001G008082P06AtanShifted.hi = N3.frac (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73c2a180523b6bb6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1873670736321535685361274746535143915622778985361866451145620347208377042842725495336153142673202364897417410282119546387469418108904616651959249810489322249279 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4453587429828915822250880847676280230438584794925794715269265950654769455651286119922188762450934581188923823233883864046204719691362711591266559581947990903007382048235843057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P06AtanShifted.hi) = N3.frac (4453587429828915822250880847676280230438584794925794715269265950654769455651286119922188762450934581188923823233883864046204719691362711591266559581947990903007382048235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1873670736293411135335512992444425257960211528911222070090544329381893334195521853160136644874543546238182763711146805161248683514720276304647587830970129834945 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4453587429831597988367631007835487604531473371166139245354927540694400469972641028430062573614525253404687391738004724283392762405243152109879682708382585107395304197148905999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P06AtanShifted.lo) = N3.frac (4453587429831597988367631007835487604531473371166139245354927540694400469972641028430062573614525253404687391738004724283392762405243152109879682708382585107395304197148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082P06AtanPositive.lo = N3.frac (4453587429828915822250880847676280230438584794925794715269265950654769455651286119922188762450934581188923823233883864046204719691362711591266559581947990903007382048235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2a3bcfb3c8c2761
  have hBridge46 : q11EdgeS001G008082P06AtanPositive.hi = N3.frac (4453587429831597988367631007835487604531473371166139245354927540694400469972641028430062573614525253404687391738004724283392762405243152109879682708382585107395304197148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99f9d3b258918507
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4453587429828915822250880847676280230438584794925794715269265950654769455651286119922188762450934581188923823233883864046204719691362711591266559581947990903007382048235843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4453587429828915822250880847676280230438584794925794715269265950654769455651286119922188762450934581188923823233883864046204719691362711591266559581947990903007382048235843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P06AtanShifted.hi) = q11EdgeS001G008082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4453587429831597988367631007835487604531473371166139245354927540694400469972641028430062573614525253404687391738004724283392762405243152109879682708382585107395304197148905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4453587429831597988367631007835487604531473371166139245354927540694400469972641028430062573614525253404687391738004724283392762405243152109879682708382585107395304197148905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P06AtanShifted.lo) = q11EdgeS001G008082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082P06AtanValue_exact : atanI q11EdgeS001G008082P06AtanArgument = q11EdgeS001G008082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082P06AtanArgument q11EdgeS001G008082P06AtanMagnitude q11EdgeS001G008082P06AtanPositive q11EdgeS001G008082P06AtanValue
    q11EdgeS001G008082P06AtanMagnitude_exact q11EdgeS001G008082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P06AtanArgument = N3.frac (1756008650557326518049) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (1756008650557326518049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756008650557326518049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P06AtanPositive.lo = N3.frac (4453587429828915822250880847676280230438584794925794715269265950654769455651286119922188762450934581188923823233883864046204719691362711591266559581947990903007382048235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2a3bcfb3c8c2761
  have hBridge10 : q11EdgeS001G008082P06AtanPositive.hi = N3.frac (4453587429831597988367631007835487604531473371166139245354927540694400469972641028430062573614525253404687391738004724283392762405243152109879682708382585107395304197148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99f9d3b258918507
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1660486657110 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4453587429828915822250880847676280230438584794925794715269265950654769455651286119922188762450934581188923823233883864046204719691362711591266559581947990903007382048235843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 132905646868465954006344808676798679707105246848885608807654823152232119948326435144242493658168327307242251037056887454121625200135737067767426069685745600112748749737951232 rfl
  have hInt13 : (4453587429828915822250880847676280230438584794925794715269265950654769455651286119922188762450934581188923823233883864046204719691362711591266559581947990903007382048235843057 : Int) * 1099511627776 < ((1660486657110 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2816091951785168256688537789195185396524867572431311460037842370365574817232644871350095532518238727869991562693461980518082201222052413533976244435583092799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G008082P06AtanPositive.lo) = N3.frac (1660486657110) 1099511627776 := root129_rdn_cert (1660486657110 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1660486657112 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4453587429831597988367631007835487604531473371166139245354927540694400469972641028430062573614525253404687391738004724283392762405243152109879682708382585107395304197148905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 132980881208433199070265413619304491291424905112268122317242536521328594067240553930325100406019164854420840534556312824017582846208221207234684428996830905878453218101428223 rfl
  have hInt17 : (4453587429831597988367631007835487604531473371166139245354927540694400469972641028430062573614525253404687391738004724283392762405243152109879682708382585107395304197148905999 : Int) * 1099511627776 ≤ (1660486657112 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2816016717445201011624617184252679584940547914167928946528254656996478343113730752564012925770387890322812973195962555148186243575979929394508986076272007494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G008082P06AtanPositive.hi) = N3.frac (1660486657112) 1099511627776 := root129_rup_cert (1660486657112 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082P06AtanValue.lo = N3.frac (830243328555) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G008082P06AtanValue.hi = N3.frac (207560832139) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660486657110 : Int) * 549755813888 = (830243328555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082P06AtanPositive.lo) = q11EdgeS001G008082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660486657112 : Int) * 137438953472 = (207560832139 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082P06AtanPositive.hi) = q11EdgeS001G008082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082P06 : EV := ⟨⟨((-54760229287 : Rat) / 68719476736), ((-876163668589 : Rat) / 1099511627776)⟩, ⟨((374221677847 : Rat) / 1099511627776), ((46777709731 : Rat) / 137438953472)⟩, ⟨((830243328555 : Rat) / 549755813888), ((207560832139 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G008082P06AtU_exact : edge q11EdgeS001G008082P06U q11EdgeS001G008082Y = q11EdgeS001G008082P06 := by
  refine q11Edge082_exact q11EdgeS001G008082P06U q11EdgeS001G008082Y q11EdgeS001G008082P06LogArgument q11EdgeS001G008082P06AtanArgument q11EdgeS001G008082P06LogValue q11EdgeS001G008082P06AtanValue q11EdgeS001G008082P06
    q11EdgeS001G008082P06LogArgument_exact q11EdgeS001G008082P06AtanArgument_exact q11EdgeS001G008082P06LogValue_exact q11EdgeS001G008082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P06U = N3.frac (1756008650557326518049) (1251731307114131005000) := rfl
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
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (1756008650557326518049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756008650557326518049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082P06LogValue.lo = N3.frac (374221677847) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G008082P06LogValue.hi = N3.frac (46777709731) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374221677847 : Int) * (1099511627776 : Int) = (374221677847 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.lo) = N3.frac (374221677847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (46777709731 : Int) * (137438953472 : Int) = (46777709731 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.hi) = N3.frac (46777709731) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082P06AtanValue.lo = N3.frac (830243328555) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G008082P06AtanValue.hi = N3.frac (207560832139) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374221677847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-725289949929 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.lo) - (1 : Rat)) = N3.frac (-725289949929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1756008650557326518049 : Int) * (-725289949929 : Int) * (1376293127023238350319260794880000 : Int) = (-1273615426237614208219863124768521 : Int) * 1251731307114131005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1273615426237614208219863124768521) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (830243328555 : Int) * (2150458010973809922373844992 : Int) = (276396768915861399108984375 : Int) * 250346261422826201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082P06AtanValue.lo) = N3.frac (276396768915861399108984375) (2150458010973809922373844992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (80958419236661079430544752640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1273615426237614208219863124768521 : Int) * 2150458010973809922373844992 + (276396768915861399108984375 : Int) * 1376293127023238350319260794880000) * (80958419236661079430544752640000 : Int) = (-64513029066556641928830183809913 : Int) * 1376293127023238350319260794880000 * 2150458010973809922373844992 := rfl
  have hBridge57 : ((q11EdgeS001G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P06AtanValue.lo)) = N3.frac (-64513029066556641928830183809913) (80958419236661079430544752640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((46777709731 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-90661243741 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.hi) - (1 : Rat)) = N3.frac (-90661243741) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172036640877904793789907599360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1756008650557326518049 : Int) * (-90661243741 : Int) * (172036640877904793789907599360000 : Int) = (-159201928279482274946163224781309 : Int) * 1251731307114131005000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.hi) - (1 : Rat))) = N3.frac (-159201928279482274946163224781309) (172036640877904793789907599360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537614502743452480593461248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (207560832139 : Int) * (537614502743452480593461248 : Int) = (69099192229048577416484375 : Int) * 250346261422826201 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082P06AtanValue.hi) = N3.frac (69099192229048577416484375) (537614502743452480593461248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172036640877904793789907599360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537614502743452480593461248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172036640877904793789907599360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-159201928279482274946163224781309 : Int) * 537614502743452480593461248 + (69099192229048577416484375 : Int) * 172036640877904793789907599360000) * (172036640877904793789907599360000 : Int) = (-137090186766186730172888224781309 : Int) * 172036640877904793789907599360000 * 537614502743452480593461248 := rfl
  have hBridge77 : ((q11EdgeS001G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P06AtanValue.hi)) = N3.frac (-137090186766186730172888224781309) (172036640877904793789907599360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (80958419236661079430544752640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-876163668592 : Int) * 80958419236661079430544752640000 ≤ (-64513029066556641928830183809913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72020404336352989778853087936512 rfl
  have hInt80 : (-64513029066556641928830183809913 : Int) * 1099511627776 < ((-876163668592 : Int)+1) * 80958419236661079430544752640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8938014900308089651691664703487 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P06AtanValue.lo))) = N3.frac (-876163668592) 1099511627776 := root129_rdn_cert (-876163668592 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172036640877904793789907599360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-876163668589 : Int)-1) * 172036640877904793789907599360000 < (-137090186766186730172888224781309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79597190949666039777495892361215 rfl
  have hInt84 : (-137090186766186730172888224781309 : Int) * 1099511627776 ≤ (-876163668589 : Int) * 172036640877904793789907599360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92439449928238754012411706998784 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P06AtanValue.hi))) = N3.frac (-876163668589) 1099511627776 := root129_rup_cert (-876163668589 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082P06.g.lo = N3.frac (-54760229287) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-876163668592 : Int) * 68719476736 = (-54760229287 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P06AtanValue.lo))) = q11EdgeS001G008082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082P06.g.hi = N3.frac (-876163668589) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-876163668589 : Int) * 1099511627776 = (-876163668589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P06AtanValue.hi))) = q11EdgeS001G008082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082P06.l.lo = N3.frac (374221677847) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374221677847 : Int) * 1099511627776 = (374221677847 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.lo) = q11EdgeS001G008082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082P06.l.hi = N3.frac (46777709731) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (46777709731 : Int) * 137438953472 = (46777709731 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P06LogValue.hi) = q11EdgeS001G008082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082P06.a.lo = N3.frac (830243328555) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (830243328555 : Int) * 549755813888 = (830243328555 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G008082P06AtanValue.lo = q11EdgeS001G008082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082P06.a.hi = N3.frac (207560832139) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (207560832139 : Int) * 137438953472 = (207560832139 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G008082P06AtanValue.hi = q11EdgeS001G008082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082P06_exact : edge (q11EdgeS001G008082X - pinnedEdge 6) q11EdgeS001G008082Y = q11EdgeS001G008082P06 := by
  rw [q11EdgeS001G008082P06U_exact]
  exact q11EdgeS001G008082P06AtU_exact

end Li2Lean.P0.Q11Data
end
