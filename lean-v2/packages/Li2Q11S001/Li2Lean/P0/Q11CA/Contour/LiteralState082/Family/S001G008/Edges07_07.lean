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
def q11EdgeS001G008082P07U : Rat := ((199942779646007517803 : Rat) / 156466413389266375625)
def q11EdgeS001G008082P07LogArgument : Rat := ((40154442234861261961026817756993361946809 : Rat) / 24481738518900796142637077442223594140625)
def q11EdgeS001G008082P07AtanArgument : Rat := ((199942779646007517803 : Rat) / 13316422278125000000)
theorem q11EdgeS001G008082P07U_exact : q11EdgeS001G008082X - pinnedEdge 7 = q11EdgeS001G008082P07U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156466413389266375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 32 - (36 : Int) * 1251731307114131005000) * (156466413389266375625 : Int) = (199942779646007517803 : Int) * 1251731307114131005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G008082X - pinnedEdge 7) = N3.frac (199942779646007517803) (156466413389266375625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082P07U = N3.frac (199942779646007517803) (156466413389266375625) := rfl
  have hInt9 : (156466413389266375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156466413389266375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199942779646007517803 : Int) * 156466413389266375625 = (199942779646007517803 : Int) * 156466413389266375625 := rfl
  have hBridge12 : (q11EdgeS001G008082X - pinnedEdge 7) = q11EdgeS001G008082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082P07LogArgument_exact : q11EdgeS001G008082P07U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082P07LogArgument := by
  have hBridge1 : q11EdgeS001G008082P07U = N3.frac (199942779646007517803) (156466413389266375625) := rfl
  have hInt2 : (156466413389266375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156466413389266375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24481738518900796142637077442223594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199942779646007517803 : Int) * (199942779646007517803 : Int) * (24481738518900796142637077442223594140625 : Int) = (39977115132571918146173302131993361946809 : Int) * 156466413389266375625 * 156466413389266375625 := rfl
  have hBridge6 : (q11EdgeS001G008082P07U * q11EdgeS001G008082P07U) = N3.frac (39977115132571918146173302131993361946809) (24481738518900796142637077442223594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07U ^ 2) = (q11EdgeS001G008082P07U * q11EdgeS001G008082P07U) := pow_two q11EdgeS001G008082P07U
  have hBridge8 : (q11EdgeS001G008082P07U ^ 2) = N3.frac (39977115132571918146173302131993361946809) (24481738518900796142637077442223594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt10 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21306275645000000 : Int) * (21306275645000000 : Int) * (62673250608386038125150918252092401 : Int) = (453957381860720166025000000000000 : Int) * 250346261422826201 * 250346261422826201 := rfl
  have hBridge14 : (q11EdgeS001G008082Y * q11EdgeS001G008082Y) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G008082Y ^ 2) = (q11EdgeS001G008082Y * q11EdgeS001G008082Y) := pow_two q11EdgeS001G008082Y
  have hBridge16 : (q11EdgeS001G008082Y ^ 2) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := hBridge15.trans hBridge14
  have hInt17 : (24481738518900796142637077442223594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24481738518900796142637077442223594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39977115132571918146173302131993361946809 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 24481738518900796142637077442223594140625) * (24481738518900796142637077442223594140625 : Int) = (40154442234861261961026817756993361946809 : Int) * 24481738518900796142637077442223594140625 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082P07U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (40154442234861261961026817756993361946809) (24481738518900796142637077442223594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082P07LogArgument = N3.frac (40154442234861261961026817756993361946809) (24481738518900796142637077442223594140625) := rfl
  have hInt23 : (24481738518900796142637077442223594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24481738518900796142637077442223594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40154442234861261961026817756993361946809 : Int) * 24481738518900796142637077442223594140625 = (40154442234861261961026817756993361946809 : Int) * 24481738518900796142637077442223594140625 := rfl
  have hBridge26 : ((q11EdgeS001G008082P07U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082P07AtanArgument_exact : q11EdgeS001G008082P07U / q11EdgeS001G008082Y = q11EdgeS001G008082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G008082P07U = N3.frac (199942779646007517803) (156466413389266375625) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (156466413389266375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13316422278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199942779646007517803 : Int) * 250346261422826201 * (13316422278125000000 : Int) = (199942779646007517803 : Int) * 156466413389266375625 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082P07U / q11EdgeS001G008082Y) = N3.frac (199942779646007517803) (13316422278125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082P07AtanArgument = N3.frac (199942779646007517803) (13316422278125000000) := rfl
  have hInt10 : (13316422278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13316422278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199942779646007517803 : Int) * 13316422278125000000 = (199942779646007517803 : Int) * 13316422278125000000 := rfl
  have hBridge13 : (q11EdgeS001G008082P07U / q11EdgeS001G008082Y) = q11EdgeS001G008082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082P07LogK : Int := 1
def q11EdgeS001G008082P07LogDown : Rat := ((901698139411 : Rat) / 1099511627776)
def q11EdgeS001G008082P07LogUp : Rat := ((225424534853 : Rat) / 274877906944)
def q11EdgeS001G008082P07LogY : Rat := ((-197813488365 : Rat) / 2001209767187)
theorem q11EdgeS001G008082P07LogK_exact : logRed q11EdgeS001G008082P07LogArgument = q11EdgeS001G008082P07LogK := by
  have hBridge1 : q11EdgeS001G008082P07LogArgument = N3.frac (40154442234861261961026817756993361946809) (24481738518900796142637077442223594140625) := rfl
  have hInt2 : (24481738518900796142637077442223594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6952442452670855571566278702063697064536 : Int) * 40154442234861261961026817756993361946809 + (11403252617923292914437749628511275871049 : Int) * 24481738518900796142637077442223594140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082P07LogArgument.num = (40154442234861261961026817756993361946809 : Int) ∧ q11EdgeS001G008082P07LogArgument.den = (24481738518900796142637077442223594140625 : Nat) := N3.canonical hInt2 (-6952442452670855571566278702063697064536) (11403252617923292914437749628511275871049) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40154442234861261961026817756993361946809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40154442234861261961026817756993361946809 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40154442234861261961026817756993361946809 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24481738518900796142637077442223594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24481738518900796142637077442223594140625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24481738518900796142637077442223594140625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24481738518900796142637077442223594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24481738518900796142637077442223594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40154442234861261961026817756993361946809 : Int) * 1 * (24481738518900796142637077442223594140625 : Int) = (40154442234861261961026817756993361946809 : Int) * 24481738518900796142637077442223594140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082P07LogArgument / pow2z (0 : Int)) = N3.frac (40154442234861261961026817756993361946809) (24481738518900796142637077442223594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24481738518900796142637077442223594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24481738518900796142637077442223594140624 rfl
  have hInt41 : (4 : Int) * 24481738518900796142637077442223594140625 < (40154442234861261961026817756993361946809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22536372628980601312532143502085709277926 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G008082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G008082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40154442234861261961026817756993361946809 : Int) - (Nat.log2 24481738518900796142637077442223594140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G008082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G008082P07LogDown_exact : rdn (q11EdgeS001G008082P07LogArgument / pow2z q11EdgeS001G008082P07LogK) = q11EdgeS001G008082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P07LogArgument = N3.frac (40154442234861261961026817756993361946809) (24481738518900796142637077442223594140625) := rfl
  have hInt10 : (24481738518900796142637077442223594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48963477037801592285274154884447188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40154442234861261961026817756993361946809 : Int) * 1 * (48963477037801592285274154884447188281250 : Int) = (40154442234861261961026817756993361946809 : Int) * 24481738518900796142637077442223594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P07LogArgument / pow2z q11EdgeS001G008082P07LogK) = N3.frac (40154442234861261961026817756993361946809) (48963477037801592285274154884447188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48963477037801592285274154884447188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901698139411 : Int) * 48963477037801592285274154884447188281250 ≤ (40154442234861261961026817756993361946809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10751954889229271029605227269171941623034 rfl
  have hInt18 : (40154442234861261961026817756993361946809 : Int) * 1099511627776 < ((901698139411 : Int)+1) * 48963477037801592285274154884447188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38211522148572321255668927615275246658215 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082P07LogArgument / pow2z q11EdgeS001G008082P07LogK)) = N3.frac (901698139411) 1099511627776 := root129_rdn_cert (901698139411 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P07LogDown = N3.frac (901698139411) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901698139411 : Int) * 1099511627776 = (901698139411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082P07LogArgument / pow2z q11EdgeS001G008082P07LogK)) = q11EdgeS001G008082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P07LogUp_exact : rup (q11EdgeS001G008082P07LogArgument / pow2z q11EdgeS001G008082P07LogK) = q11EdgeS001G008082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P07LogArgument = N3.frac (40154442234861261961026817756993361946809) (24481738518900796142637077442223594140625) := rfl
  have hInt10 : (24481738518900796142637077442223594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48963477037801592285274154884447188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40154442234861261961026817756993361946809 : Int) * 1 * (48963477037801592285274154884447188281250 : Int) = (40154442234861261961026817756993361946809 : Int) * 24481738518900796142637077442223594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P07LogArgument / pow2z q11EdgeS001G008082P07LogK) = N3.frac (40154442234861261961026817756993361946809) (48963477037801592285274154884447188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48963477037801592285274154884447188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901698139412 : Int)-1) * 48963477037801592285274154884447188281250 < (40154442234861261961026817756993361946809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10751954889229271029605227269171941623033 rfl
  have hInt18 : (40154442234861261961026817756993361946809 : Int) * 1099511627776 ≤ (901698139412 : Int) * 48963477037801592285274154884447188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38211522148572321255668927615275246658216 rfl
  have hBridge19 : (rup (q11EdgeS001G008082P07LogArgument / pow2z q11EdgeS001G008082P07LogK)) = N3.frac (901698139412) 1099511627776 := root129_rup_cert (901698139412 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P07LogUp = N3.frac (225424534853) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901698139412 : Int) * 274877906944 = (225424534853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082P07LogArgument / pow2z q11EdgeS001G008082P07LogK)) = q11EdgeS001G008082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P07LogY_exact : logCoordinate q11EdgeS001G008082P07LogDown = q11EdgeS001G008082P07LogY := by
  have hBridge1 : q11EdgeS001G008082P07LogDown = N3.frac (901698139411) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((901698139411 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197813488365 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082P07LogDown - (1 : Rat)) = N3.frac (-197813488365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((901698139411 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001209767187 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082P07LogDown + (1 : Rat)) = N3.frac (2001209767187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197813488365 : Int) * 1099511627776 * (2001209767187 : Int) = (-197813488365 : Int) * 1099511627776 * (2001209767187 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082P07LogDown - (1 : Rat)) / (q11EdgeS001G008082P07LogDown + (1 : Rat))) = N3.frac (-197813488365) (2001209767187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082P07LogDown = ((q11EdgeS001G008082P07LogDown - (1 : Rat)) / (q11EdgeS001G008082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082P07LogDown = N3.frac (-197813488365) (2001209767187) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt23 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197813488365 : Int) * 2001209767187 = (-197813488365 : Int) * 2001209767187 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082P07LogDown = q11EdgeS001G008082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082P07LogH0 : Rat := ((79586122347327149121684144065639367575288824714097369740801570174701988089513170945258397279474646419181576878671155625377148 : Rat) / 79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373)
def q11EdgeS001G008082P07LogH1 : Rat := ((19924527187234897210677015545517767390347522440363588572133657257634868820148590794170067056483981197 : Rat) / 59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351)
def q11EdgeS001G008082P07LogH2 : Rat := ((4980694626722011358375130967560129430478667884324350536536335178473825263968 : Rat) / 24729561330363868238053212614937900185775786083505328004776598317251388345465)
def q11EdgeS001G008082P07LogH3 : Rat := ((177777684874257329504414848166352488486805227215271 : Rat) / 1234983572055307893476383347291615985510659775891997)
def q11EdgeS001G008082P07LogH4 : Rat := ((44405417440743284074181684 : Rat) / 396479212696180027447403931)
def q11EdgeS001G008082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P07LogP1 : Rat := ((39130176179129990373225 : Rat) / 4004840532284646741892969)
def q11EdgeS001G008082P07LogP2 : Rat := ((1531170687809752132452753326311681174796900625 : Rat) / 16038747689029972642550433081709298513125451634961)
def q11EdgeS001G008082P07LogP3 : Rat := ((59914978774315246026376750689696633675046531647994267450816985765625 : Rat) / 64232626832113943475462889908929610872144898918195657155263891733120489209)
def q11EdgeS001G008082P07LogP4 : Rat := ((2344483675207789427550493127392165447784411460982360299350678419643233621357718106125390625 : Rat) / 257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521)
def q11EdgeS001G008082P07LogP5 : Rat := ((91740059259974975041144532720298622495282950735564987819997290404267043341910063783890912329294501560992666015625 : Rat) / 1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849)
def q11EdgeS001G008082P07LogP6 : Rat := ((3589804681526646461034001103457673665270914301209250826068578493869559566230509114333360922037988644294004281677165998553733867431640625 : Rat) / 4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681)
theorem q11EdgeS001G008082P07LogH6_exact : hsum (q11EdgeS001G008082P07LogY ^ 2) 6 0 = q11EdgeS001G008082P07LogH6 := by
  have hBridge1 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt2 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge6 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge8 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082P07LogH5_exact : hsum (q11EdgeS001G008082P07LogY ^ 2) 5 1 = q11EdgeS001G008082P07LogH5 := by
  have hBridge1 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt2 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge6 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge8 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39130176179129990373225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4004840532284646741892969 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH6)) = q11EdgeS001G008082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 5 0 q11EdgeS001G008082P07LogH6 q11EdgeS001G008082P07LogH5 q11EdgeS001G008082P07LogH6_exact hBridge32
theorem q11EdgeS001G008082P07LogH4_exact : hsum (q11EdgeS001G008082P07LogY ^ 2) 4 2 = q11EdgeS001G008082P07LogH4 := by
  have hBridge1 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt2 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge6 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge8 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P07LogH4 = N3.frac (44405417440743284074181684) (396479212696180027447403931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44053245855131114160822659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39130176179129990373225 : Int) * (1 : Int) * (44053245855131114160822659 : Int) = (39130176179129990373225 : Int) * 4004840532284646741892969 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH5) = N3.frac (39130176179129990373225) (44053245855131114160822659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44053245855131114160822659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396479212696180027447403931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44053245855131114160822659 + (39130176179129990373225 : Int) * 9) * (396479212696180027447403931 : Int) = (44405417440743284074181684 : Int) * 9 * 44053245855131114160822659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH5)) = N3.frac (44405417440743284074181684) (396479212696180027447403931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396479212696180027447403931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396479212696180027447403931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44405417440743284074181684 : Int) * 396479212696180027447403931 = (44405417440743284074181684 : Int) * 396479212696180027447403931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH5)) = q11EdgeS001G008082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 4 1 q11EdgeS001G008082P07LogH5 q11EdgeS001G008082P07LogH4 q11EdgeS001G008082P07LogH5_exact hBridge32
theorem q11EdgeS001G008082P07LogH3_exact : hsum (q11EdgeS001G008082P07LogY ^ 2) 3 3 = q11EdgeS001G008082P07LogH3 := by
  have hBridge1 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt2 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge6 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge8 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P07LogH3 = N3.frac (177777684874257329504414848166352488486805227215271) (1234983572055307893476383347291615985510659775891997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P07LogH4 = N3.frac (44405417440743284074181684) (396479212696180027447403931) := rfl
  have hInt19 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396479212696180027447403931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176426224579329699068054763898802283644379967984571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39130176179129990373225 : Int) * (44405417440743284074181684 : Int) * (176426224579329699068054763898802283644379967984571 : Int) = (193065756418232919480012038221457834632179890100 : Int) * 4004840532284646741892969 * 396479212696180027447403931 := rfl
  have hBridge23 : ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH4) = N3.frac (193065756418232919480012038221457834632179890100) (176426224579329699068054763898802283644379967984571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176426224579329699068054763898802283644379967984571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1234983572055307893476383347291615985510659775891997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176426224579329699068054763898802283644379967984571 + (193065756418232919480012038221457834632179890100 : Int) * 7) * (1234983572055307893476383347291615985510659775891997 : Int) = (177777684874257329504414848166352488486805227215271 : Int) * 7 * 176426224579329699068054763898802283644379967984571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH4)) = N3.frac (177777684874257329504414848166352488486805227215271) (1234983572055307893476383347291615985510659775891997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1234983572055307893476383347291615985510659775891997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1234983572055307893476383347291615985510659775891997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177777684874257329504414848166352488486805227215271 : Int) * 1234983572055307893476383347291615985510659775891997 = (177777684874257329504414848166352488486805227215271 : Int) * 1234983572055307893476383347291615985510659775891997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH4)) = q11EdgeS001G008082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 3 2 q11EdgeS001G008082P07LogH4 q11EdgeS001G008082P07LogH3 q11EdgeS001G008082P07LogH4_exact hBridge32
theorem q11EdgeS001G008082P07LogH2_exact : hsum (q11EdgeS001G008082P07LogY ^ 2) 2 4 = q11EdgeS001G008082P07LogH2 := by
  have hBridge1 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt2 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge6 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge8 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P07LogH2 = N3.frac (4980694626722011358375130967560129430478667884324350536536335178473825263968) (24729561330363868238053212614937900185775786083505328004776598317251388345465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P07LogH3 = N3.frac (177777684874257329504414848166352488486805227215271) (1234983572055307893476383347291615985510659775891997) := rfl
  have hInt19 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1234983572055307893476383347291615985510659775891997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4945912266072773647610642522987580037155157216701065600955319663450277669093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39130176179129990373225 : Int) * (177777684874257329504414848166352488486805227215271 : Int) * (4945912266072773647610642522987580037155157216701065600955319663450277669093 : Int) = (6956472129847542152897688914509878664702133524656987116203103004709518975 : Int) * 4004840532284646741892969 * 1234983572055307893476383347291615985510659775891997 := rfl
  have hBridge23 : ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH3) = N3.frac (6956472129847542152897688914509878664702133524656987116203103004709518975) (4945912266072773647610642522987580037155157216701065600955319663450277669093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4945912266072773647610642522987580037155157216701065600955319663450277669093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24729561330363868238053212614937900185775786083505328004776598317251388345465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4945912266072773647610642522987580037155157216701065600955319663450277669093 + (6956472129847542152897688914509878664702133524656987116203103004709518975 : Int) * 5) * (24729561330363868238053212614937900185775786083505328004776598317251388345465 : Int) = (4980694626722011358375130967560129430478667884324350536536335178473825263968 : Int) * 5 * 4945912266072773647610642522987580037155157216701065600955319663450277669093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH3)) = N3.frac (4980694626722011358375130967560129430478667884324350536536335178473825263968) (24729561330363868238053212614937900185775786083505328004776598317251388345465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24729561330363868238053212614937900185775786083505328004776598317251388345465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24729561330363868238053212614937900185775786083505328004776598317251388345465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4980694626722011358375130967560129430478667884324350536536335178473825263968 : Int) * 24729561330363868238053212614937900185775786083505328004776598317251388345465 = (4980694626722011358375130967560129430478667884324350536536335178473825263968 : Int) * 24729561330363868238053212614937900185775786083505328004776598317251388345465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH3)) = q11EdgeS001G008082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 2 3 q11EdgeS001G008082P07LogH3 q11EdgeS001G008082P07LogH2 q11EdgeS001G008082P07LogH3_exact hBridge32
theorem q11EdgeS001G008082P07LogH1_exact : hsum (q11EdgeS001G008082P07LogY ^ 2) 1 5 = q11EdgeS001G008082P07LogH1 := by
  have hBridge1 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt2 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge6 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge8 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P07LogH1 = N3.frac (19924527187234897210677015545517767390347522440363588572133657257634868820148590794170067056483981197) (59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P07LogH2 = N3.frac (4980694626722011358375130967560129430478667884324350536536335178473825263968) (24729561330363868238053212614937900185775786083505328004776598317251388345465) := rfl
  have hInt19 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24729561330363868238053212614937900185775786083505328004776598317251388345465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19807589912292050177838672348569192707810699678439305617571794788381743053271939276079929875805307117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39130176179129990373225 : Int) * (4980694626722011358375130967560129430478667884324350536536335178473825263968 : Int) * (19807589912292050177838672348569192707810699678439305617571794788381743053271939276079929875805307117 : Int) = (38979091647615677612781065649524894178940920641427651520620823084375255625550506030045726892891360 : Int) * 4004840532284646741892969 * 24729561330363868238053212614937900185775786083505328004776598317251388345465 := rfl
  have hBridge23 : ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH2) = N3.frac (38979091647615677612781065649524894178940920641427651520620823084375255625550506030045726892891360) (19807589912292050177838672348569192707810699678439305617571794788381743053271939276079929875805307117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19807589912292050177838672348569192707810699678439305617571794788381743053271939276079929875805307117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19807589912292050177838672348569192707810699678439305617571794788381743053271939276079929875805307117 + (38979091647615677612781065649524894178940920641427651520620823084375255625550506030045726892891360 : Int) * 3) * (59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351 : Int) = (19924527187234897210677015545517767390347522440363588572133657257634868820148590794170067056483981197 : Int) * 3 * 19807589912292050177838672348569192707810699678439305617571794788381743053271939276079929875805307117 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH2)) = N3.frac (19924527187234897210677015545517767390347522440363588572133657257634868820148590794170067056483981197) (59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19924527187234897210677015545517767390347522440363588572133657257634868820148590794170067056483981197 : Int) * 59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351 = (19924527187234897210677015545517767390347522440363588572133657257634868820148590794170067056483981197 : Int) * 59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH2)) = q11EdgeS001G008082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 1 4 q11EdgeS001G008082P07LogH2 q11EdgeS001G008082P07LogH1 q11EdgeS001G008082P07LogH2_exact hBridge32
theorem q11EdgeS001G008082P07LogH0_exact : hsum (q11EdgeS001G008082P07LogY ^ 2) 0 6 = q11EdgeS001G008082P07LogH0 := by
  have hBridge1 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt2 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge6 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge8 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P07LogH0 = N3.frac (79586122347327149121684144065639367575288824714097369740801570174701988089513170945258397279474646419181576878671155625377148) (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P07LogH1 = N3.frac (19924527187234897210677015545517767390347522440363588572133657257634868820148590794170067056483981197) (59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351) := rfl
  have hInt19 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39130176179129990373225 : Int) * (19924527187234897210677015545517767390347522440363588572133657257634868820148590794170067056483981197 : Int) * (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 : Int) = (259883419707455614812049207302064149488243532895507750116245994703348802909157469771052426908584698233576312045010637416775 : Int) * 4004840532284646741892969 * 59422769736876150533516017045707578123432099035317916852715384365145229159815817828239789627415921351 := rfl
  have hBridge23 : ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH1) = N3.frac (259883419707455614812049207302064149488243532895507750116245994703348802909157469771052426908584698233576312045010637416775) (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 + (259883419707455614812049207302064149488243532895507750116245994703348802909157469771052426908584698233576312045010637416775 : Int) * 1) * (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 : Int) = (79586122347327149121684144065639367575288824714097369740801570174701988089513170945258397279474646419181576878671155625377148 : Int) * 1 * 79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH1)) = N3.frac (79586122347327149121684144065639367575288824714097369740801570174701988089513170945258397279474646419181576878671155625377148) (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79586122347327149121684144065639367575288824714097369740801570174701988089513170945258397279474646419181576878671155625377148 : Int) * 79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 = (79586122347327149121684144065639367575288824714097369740801570174701988089513170945258397279474646419181576878671155625377148 : Int) * 79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P07LogY ^ 2) * q11EdgeS001G008082P07LogH1)) = q11EdgeS001G008082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 0 5 q11EdgeS001G008082P07LogH1 q11EdgeS001G008082P07LogH0 q11EdgeS001G008082P07LogH1_exact hBridge32
theorem q11EdgeS001G008082P07LogP0_exact : (q11EdgeS001G008082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P07LogP0 := by
  have hBridge1 : q11EdgeS001G008082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082P07LogP1_exact : (q11EdgeS001G008082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P07LogP1 := by
  have hBridge1 : q11EdgeS001G008082P07LogP1 = N3.frac (39130176179129990373225) (4004840532284646741892969) := rfl
  have hBridge2 : q11EdgeS001G008082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt4 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge8 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge10 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39130176179129990373225 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 1 * 4004840532284646741892969 := rfl
  have hBridge15 : (q11EdgeS001G008082P07LogP0 * (q11EdgeS001G008082P07LogY ^ 2)) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39130176179129990373225 : Int) * 4004840532284646741892969 = (39130176179129990373225 : Int) * 4004840532284646741892969 := rfl
  have hBridge19 : (q11EdgeS001G008082P07LogP0 * (q11EdgeS001G008082P07LogY ^ 2)) = q11EdgeS001G008082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 0 q11EdgeS001G008082P07LogP0 q11EdgeS001G008082P07LogP1 q11EdgeS001G008082P07LogP0_exact hBridge19
theorem q11EdgeS001G008082P07LogP2_exact : (q11EdgeS001G008082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P07LogP2 := by
  have hBridge1 : q11EdgeS001G008082P07LogP2 = N3.frac (1531170687809752132452753326311681174796900625) (16038747689029972642550433081709298513125451634961) := rfl
  have hBridge2 : q11EdgeS001G008082P07LogP1 = N3.frac (39130176179129990373225) (4004840532284646741892969) := rfl
  have hBridge3 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt4 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge8 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge10 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge9.trans hBridge8
  have hInt11 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16038747689029972642550433081709298513125451634961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39130176179129990373225 : Int) * (39130176179129990373225 : Int) * (16038747689029972642550433081709298513125451634961 : Int) = (1531170687809752132452753326311681174796900625 : Int) * 4004840532284646741892969 * 4004840532284646741892969 := rfl
  have hBridge15 : (q11EdgeS001G008082P07LogP1 * (q11EdgeS001G008082P07LogY ^ 2)) = N3.frac (1531170687809752132452753326311681174796900625) (16038747689029972642550433081709298513125451634961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16038747689029972642550433081709298513125451634961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16038747689029972642550433081709298513125451634961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1531170687809752132452753326311681174796900625 : Int) * 16038747689029972642550433081709298513125451634961 = (1531170687809752132452753326311681174796900625 : Int) * 16038747689029972642550433081709298513125451634961 := rfl
  have hBridge19 : (q11EdgeS001G008082P07LogP1 * (q11EdgeS001G008082P07LogY ^ 2)) = q11EdgeS001G008082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 1 q11EdgeS001G008082P07LogP1 q11EdgeS001G008082P07LogP2 q11EdgeS001G008082P07LogP1_exact hBridge19
theorem q11EdgeS001G008082P07LogP3_exact : (q11EdgeS001G008082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P07LogP3 := by
  have hBridge1 : q11EdgeS001G008082P07LogP3 = N3.frac (59914978774315246026376750689696633675046531647994267450816985765625) (64232626832113943475462889908929610872144898918195657155263891733120489209) := rfl
  have hBridge2 : q11EdgeS001G008082P07LogP2 = N3.frac (1531170687809752132452753326311681174796900625) (16038747689029972642550433081709298513125451634961) := rfl
  have hBridge3 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt4 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge8 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge10 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge9.trans hBridge8
  have hInt11 : (16038747689029972642550433081709298513125451634961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64232626832113943475462889908929610872144898918195657155263891733120489209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1531170687809752132452753326311681174796900625 : Int) * (39130176179129990373225 : Int) * (64232626832113943475462889908929610872144898918195657155263891733120489209 : Int) = (59914978774315246026376750689696633675046531647994267450816985765625 : Int) * 16038747689029972642550433081709298513125451634961 * 4004840532284646741892969 := rfl
  have hBridge15 : (q11EdgeS001G008082P07LogP2 * (q11EdgeS001G008082P07LogY ^ 2)) = N3.frac (59914978774315246026376750689696633675046531647994267450816985765625) (64232626832113943475462889908929610872144898918195657155263891733120489209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64232626832113943475462889908929610872144898918195657155263891733120489209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64232626832113943475462889908929610872144898918195657155263891733120489209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59914978774315246026376750689696633675046531647994267450816985765625 : Int) * 64232626832113943475462889908929610872144898918195657155263891733120489209 = (59914978774315246026376750689696633675046531647994267450816985765625 : Int) * 64232626832113943475462889908929610872144898918195657155263891733120489209 := rfl
  have hBridge19 : (q11EdgeS001G008082P07LogP2 * (q11EdgeS001G008082P07LogY ^ 2)) = q11EdgeS001G008082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 2 q11EdgeS001G008082P07LogP2 q11EdgeS001G008082P07LogP3 q11EdgeS001G008082P07LogP2_exact hBridge19
theorem q11EdgeS001G008082P07LogP4_exact : (q11EdgeS001G008082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P07LogP4 := by
  have hBridge1 : q11EdgeS001G008082P07LogP4 = N3.frac (2344483675207789427550493127392165447784411460982360299350678419643233621357718106125390625) (257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521) := rfl
  have hBridge2 : q11EdgeS001G008082P07LogP3 = N3.frac (59914978774315246026376750689696633675046531647994267450816985765625) (64232626832113943475462889908929610872144898918195657155263891733120489209) := rfl
  have hBridge3 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt4 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge8 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge10 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge9.trans hBridge8
  have hInt11 : (64232626832113943475462889908929610872144898918195657155263891733120489209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59914978774315246026376750689696633675046531647994267450816985765625 : Int) * (39130176179129990373225 : Int) * (257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521 : Int) = (2344483675207789427550493127392165447784411460982360299350678419643233621357718106125390625 : Int) * 64232626832113943475462889908929610872144898918195657155263891733120489209 * 4004840532284646741892969 := rfl
  have hBridge15 : (q11EdgeS001G008082P07LogP3 * (q11EdgeS001G008082P07LogY ^ 2)) = N3.frac (2344483675207789427550493127392165447784411460982360299350678419643233621357718106125390625) (257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2344483675207789427550493127392165447784411460982360299350678419643233621357718106125390625 : Int) * 257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521 = (2344483675207789427550493127392165447784411460982360299350678419643233621357718106125390625 : Int) * 257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521 := rfl
  have hBridge19 : (q11EdgeS001G008082P07LogP3 * (q11EdgeS001G008082P07LogY ^ 2)) = q11EdgeS001G008082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 3 q11EdgeS001G008082P07LogP3 q11EdgeS001G008082P07LogP4 q11EdgeS001G008082P07LogP3_exact hBridge19
theorem q11EdgeS001G008082P07LogP5_exact : (q11EdgeS001G008082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P07LogP5 := by
  have hBridge1 : q11EdgeS001G008082P07LogP5 = N3.frac (91740059259974975041144532720298622495282950735564987819997290404267043341910063783890912329294501560992666015625) (1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849) := rfl
  have hBridge2 : q11EdgeS001G008082P07LogP4 = N3.frac (2344483675207789427550493127392165447784411460982360299350678419643233621357718106125390625) (257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521) := rfl
  have hBridge3 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt4 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge8 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge10 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge9.trans hBridge8
  have hInt11 : (257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2344483675207789427550493127392165447784411460982360299350678419643233621357718106125390625 : Int) * (39130176179129990373225 : Int) * (1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849 : Int) = (91740059259974975041144532720298622495282950735564987819997290404267043341910063783890912329294501560992666015625 : Int) * 257241427432364288023878861669729775426112982836874098929503828420542117574960250338700387997471521 * 4004840532284646741892969 := rfl
  have hBridge15 : (q11EdgeS001G008082P07LogP4 * (q11EdgeS001G008082P07LogY ^ 2)) = N3.frac (91740059259974975041144532720298622495282950735564987819997290404267043341910063783890912329294501560992666015625) (1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91740059259974975041144532720298622495282950735564987819997290404267043341910063783890912329294501560992666015625 : Int) * 1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849 = (91740059259974975041144532720298622495282950735564987819997290404267043341910063783890912329294501560992666015625 : Int) * 1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849 := rfl
  have hBridge19 : (q11EdgeS001G008082P07LogP4 * (q11EdgeS001G008082P07LogY ^ 2)) = q11EdgeS001G008082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 4 q11EdgeS001G008082P07LogP4 q11EdgeS001G008082P07LogP5 q11EdgeS001G008082P07LogP4_exact hBridge19
theorem q11EdgeS001G008082P07LogP6_exact : (q11EdgeS001G008082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P07LogP6 := by
  have hBridge1 : q11EdgeS001G008082P07LogP6 = N3.frac (3589804681526646461034001103457673665270914301209250826068578493869559566230509114333360922037988644294004281677165998553733867431640625) (4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681) := rfl
  have hBridge2 : q11EdgeS001G008082P07LogP5 = N3.frac (91740059259974975041144532720298622495282950735564987819997290404267043341910063783890912329294501560992666015625) (1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849) := rfl
  have hBridge3 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hInt4 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge8 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge10 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge9.trans hBridge8
  have hInt11 : (1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91740059259974975041144532720298622495282950735564987819997290404267043341910063783890912329294501560992666015625 : Int) * (39130176179129990373225 : Int) * (4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681 : Int) = (3589804681526646461034001103457673665270914301209250826068578493869559566230509114333360922037988644294004281677165998553733867431640625 : Int) * 1030210895163892123465871361796588356179228327028595610268640573766216094631220954227108374708650152220103903462677207635849 * 4004840532284646741892969 := rfl
  have hBridge15 : (q11EdgeS001G008082P07LogP5 * (q11EdgeS001G008082P07LogY ^ 2)) = N3.frac (3589804681526646461034001103457673665270914301209250826068578493869559566230509114333360922037988644294004281677165998553733867431640625) (4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3589804681526646461034001103457673665270914301209250826068578493869559566230509114333360922037988644294004281677165998553733867431640625 : Int) * 4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681 = (3589804681526646461034001103457673665270914301209250826068578493869559566230509114333360922037988644294004281677165998553733867431640625 : Int) * 4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681 := rfl
  have hBridge19 : (q11EdgeS001G008082P07LogP5 * (q11EdgeS001G008082P07LogY ^ 2)) = q11EdgeS001G008082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07LogY ^ 2) 5 q11EdgeS001G008082P07LogP5 q11EdgeS001G008082P07LogP6 q11EdgeS001G008082P07LogP5_exact hBridge19
def q11EdgeS001G008082P07LogPositive : QI := ⟨((544044513095 : Rat) / 1099511627776), ((544044513097 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082P07LogPositive_exact : logPos q11EdgeS001G008082P07LogArgument q11EdgeS001G008082P07LogK = q11EdgeS001G008082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082P07LogArgument q11EdgeS001G008082P07LogK q11EdgeS001G008082P07LogDown q11EdgeS001G008082P07LogUp q11EdgeS001G008082P07LogY q11EdgeS001G008082P07LogH0 q11EdgeS001G008082P07LogP6 q11EdgeS001G008082P07LogPositive
    q11EdgeS001G008082P07LogDown_exact q11EdgeS001G008082P07LogUp_exact q11EdgeS001G008082P07LogY_exact q11EdgeS001G008082P07LogH0_exact q11EdgeS001G008082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P07LogDown = N3.frac (901698139411) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P07LogUp = N3.frac (225424534853) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G008082P07LogY = N3.frac (-197813488365) (2001209767187) := rfl
  have hBridge7 : q11EdgeS001G008082P07LogH0 = N3.frac (79586122347327149121684144065639367575288824714097369740801570174701988089513170945258397279474646419181576878671155625377148) (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373) := rfl
  have hBridge8 : q11EdgeS001G008082P07LogP6 = N3.frac (3589804681526646461034001103457673665270914301209250826068578493869559566230509114333360922037988644294004281677165998553733867431640625) (4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (901698139411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901698139410 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001209767187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001209767186 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197813488365 : Int) * 1 < (0 : Int) * 2001209767187 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197813488364 rfl
  have hBridge16 : q11EdgeS001G008082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G008082P07LogY) = N3.frac (197813488365) (2001209767187) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197813488365) (2001209767187))
  have hInt18 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197813488365 : Int) * (79586122347327149121684144065639367575288824714097369740801570174701988089513170945258397279474646419181576878671155625377148 : Int) * (158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751 : Int) = (-15743208486968465501630886401333336834140354189096624500699154467527142738287282219294128022161905622753263770711369659961646764634883020 : Int) * 2001209767187 * 79326238927619693506872094858337303425800581181201861990685324179998639286604013475487344852566061720948000566626144987960373 := rfl
  have hBridge22 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogH0) = N3.frac (-15743208486968465501630886401333336834140354189096624500699154467527142738287282219294128022161905622753263770711369659961646764634883020) (158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15743208486968465501630886401333336834140354189096624500699154467527142738287282219294128022161905622753263770711369659961646764634883020 : Int) * (158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751 : Int) = (-31486416973936931003261772802666673668280708378193249001398308935054285476574564438588256044323811245506527541422739319923293529269766040 : Int) * 1 * 158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogH0)) = N3.frac (-31486416973936931003261772802666673668280708378193249001398308935054285476574564438588256044323811245506527541422739319923293529269766040) (158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8256651993683468911221362890623318691992406916828142238644298449003701132809962398128076125732954641490805738924960956487538680091994149372087408059296944669347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197813488365 : Int) * (3589804681526646461034001103457673665270914301209250826068578493869559566230509114333360922037988644294004281677165998553733867431640625 : Int) * (8256651993683468911221362890623318691992406916828142238644298449003701132809962398128076125732954641490805738924960956487538680091994149372087408059296944669347 : Int) = (710111786601793810157217803148221690855034910695168243712883390589155345082213261596208745482907338776054139612806258941082641212495295206298828125 : Int) * 2001209767187 * 4125830349753604133702710895084748881605652725143773086053708472586950775378762481890409213468249137608892726432559938952491616291356136043485445681 := rfl
  have hBridge32 : ((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) = N3.frac (710111786601793810157217803148221690855034910695168243712883390589155345082213261596208745482907338776054139612806258941082641212495295206298828125) (8256651993683468911221362890623318691992406916828142238644298449003701132809962398128076125732954641490805738924960956487538680091994149372087408059296944669347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001209767187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197813488365 : Int) * (-197813488365 : Int) * (4004840532284646741892969 : Int) = (39130176179129990373225 : Int) * 2001209767187 * 2001209767187 := rfl
  have hBridge37 : (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) = N3.frac (39130176179129990373225) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G008082P07LogY ^ 2) = (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogY) := pow_two q11EdgeS001G008082P07LogY
  have hBridge39 : (q11EdgeS001G008082P07LogY ^ 2) = N3.frac (39130176179129990373225) (4004840532284646741892969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4004840532284646741892969 - (39130176179129990373225 : Int) * 1) * (4004840532284646741892969 : Int) = (3965710356105516751519744 : Int) * 1 * 4004840532284646741892969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2)) = N3.frac (3965710356105516751519744) (4004840532284646741892969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8256651993683468911221362890623318691992406916828142238644298449003701132809962398128076125732954641490805738924960956487538680091994149372087408059296944669347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4004840532284646741892969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8175978557485926055310397941706323184636295465275997289185414355797563046879777783096173438163165678233683594639813189696005823478796735563796836195905067548672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3965710356105516751519744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (710111786601793810157217803148221690855034910695168243712883390589155345082213261596208745482907338776054139612806258941082641212495295206298828125 : Int) * 4004840532284646741892969 * (8175978557485926055310397941706323184636295465275997289185414355797563046879777783096173438163165678233683594639813189696005823478796735563796836195905067548672 : Int) = (710111786601793810157217803148221690855034910695168243712883390589155345082213261596208745482907338776054139612806258941082641212495295206298828125 : Int) * 8256651993683468911221362890623318691992406916828142238644298449003701132809962398128076125732954641490805738924960956487538680091994149372087408059296944669347 * (3965710356105516751519744 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) / ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2))) = N3.frac (710111786601793810157217803148221690855034910695168243712883390589155345082213261596208745482907338776054139612806258941082641212495295206298828125) (8175978557485926055310397941706323184636295465275997289185414355797563046879777783096173438163165678233683594639813189696005823478796735563796836195905067548672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8175978557485926055310397941706323184636295465275997289185414355797563046879777783096173438163165678233683594639813189696005823478796735563796836195905067548672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4087989278742963027655198970853161592318147732637998644592707177898781523439888891548086719081582839116841797319906594848002911739398367781898418097952533774336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (710111786601793810157217803148221690855034910695168243712883390589155345082213261596208745482907338776054139612806258941082641212495295206298828125 : Int) * (4087989278742963027655198970853161592318147732637998644592707177898781523439888891548086719081582839116841797319906594848002911739398367781898418097952533774336 : Int) = (710111786601793810157217803148221690855034910695168243712883390589155345082213261596208745482907338776054139612806258941082641212495295206298828125 : Int) * 1 * 8175978557485926055310397941706323184636295465275997289185414355797563046879777783096173438163165678233683594639813189696005823478796735563796836195905067548672 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) / ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2)))) = N3.frac (710111786601793810157217803148221690855034910695168243712883390589155345082213261596208745482907338776054139612806258941082641212495295206298828125) (4087989278742963027655198970853161592318147732637998644592707177898781523439888891548086719081582839116841797319906594848002911739398367781898418097952533774336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G008082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G008082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G008082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G008082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((225424534853 : Int) * 1099511627776 - (901698139411 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G008082P07LogUp - q11EdgeS001G008082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901698139411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901698139411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (901698139411 : Int) = (1 : Int) * 1099511627776 * (901698139411 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G008082P07LogUp - q11EdgeS001G008082P07LogDown) / q11EdgeS001G008082P07LogDown) = N3.frac (1) (901698139411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4087989278742963027655198970853161592318147732637998644592707177898781523439888891548086719081582839116841797319906594848002911739398367781898418097952533774336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31486416973936931003261772802666673668280708378193249001398308935054285476574564438588256044323811245506527541422739319923293529269766040 : Int) * 4087989278742963027655198970853161592318147732637998644592707177898781523439888891548086719081582839116841797319906594848002911739398367781898418097952533774336 - (710111786601793810157217803148221690855034910695168243712883390589155345082213261596208745482907338776054139612806258941082641212495295206298828125 : Int) * 158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751) * (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 : Int) = (-62433004935153785510857655685647906330027489227906013626735653757120555701743418207348461528388545822310818785427517859928032229788651378396957951304745670112505 : Int) * 158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751 * 4087989278742963027655198970853161592318147732637998644592707177898781523439888891548086719081582839116841797319906594848002911739398367781898418097952533774336 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) / ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2))))) = N3.frac (-62433004935153785510857655685647906330027489227906013626735653757120555701743418207348461528388545822310818785427517859928032229788651378396957951304745670112505) (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G008082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62433004935153785510857655685647906330027489227906013626735653757120555701743418207348461528388545822310818785427517859928032229788651378396957951304745670112505 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872) * (150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000 : Int) = (74268588902608796141348006860162567648516165048082604592242403366068544304520797913365110280077261526386478015697853940988073229749162777604422606153600369154383972235483172787 : Int) * 314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) / ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2))))) + ((q11EdgeS001G008082P07LogK : Rat) * L2.lo)) = N3.frac (74268588902608796141348006860162567648516165048082604592242403366068544304520797913365110280077261526386478015697853940988073229749162777604422606153600369154383972235483172787) (150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4087989278742963027655198970853161592318147732637998644592707177898781523439888891548086719081582839116841797319906594848002911739398367781898418097952533774336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31486416973936931003261772802666673668280708378193249001398308935054285476574564438588256044323811245506527541422739319923293529269766040 : Int) * 4087989278742963027655198970853161592318147732637998644592707177898781523439888891548086719081582839116841797319906594848002911739398367781898418097952533774336 + (710111786601793810157217803148221690855034910695168243712883390589155345082213261596208745482907338776054139612806258941082641212495295206298828125 : Int) * 158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751) * (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 : Int) = (-62433004935044428295720979438883694788342663087514338250488597847588771659592688284205800686102729675506451055256005522427660065911724651650233675842975650581255 : Int) * 158748444136162143386963800536040174734663758594722271695230281964832698608721609575139840123768511216115820774871051693423484969311680751 * 4087989278742963027655198970853161592318147732637998644592707177898781523439888891548086719081582839116841797319906594848002911739398367781898418097952533774336 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) / ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2))))) = N3.frac (-62433004935044428295720979438883694788342663087514338250488597847588771659592688284205800686102729675506451055256005522427660065911724651650233675842975650581255) (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901698139411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62433004935044428295720979438883694788342663087514338250488597847588771659592688284205800686102729675506451055256005522427660065911724651650233675842975650581255 : Int) * 901698139411 + (1 : Int) * 314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872) * (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 : Int) = (-62433004934695336775282861357961955423971125259762655014279563057120245302996046972136228071193952168711824829106718283579010570543850457104804564825330738301703 : Int) * 314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 * 901698139411 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) / ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2))))) + ((q11EdgeS001G008082P07LogUp - q11EdgeS001G008082P07LogDown) / q11EdgeS001G008082P07LogDown)) = N3.frac (-62433004934695336775282861357961955423971125259762655014279563057120245302996046972136228071193952168711824829106718283579010570543850457104804564825330738301703) (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G008082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62433004934695336775282861357961955423971125259762655014279563057120245302996046972136228071193952168711824829106718283579010570543850457104804564825330738301703 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872) * (150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000 : Int) = (74268588902827401533751404182888416351512330461414138050506080999074371394965844189414933866779353267113042725213464375978488076950716946827945560466567958594733636062207389773 : Int) * 314775174463208153129450320755693442608497375413125895633638452698206177304871444649202677369281878611996818393632807803296224203933674319206178193542345100623872 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) / ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2))))) + ((q11EdgeS001G008082P07LogUp - q11EdgeS001G008082P07LogDown) / q11EdgeS001G008082P07LogDown)) + ((q11EdgeS001G008082P07LogK : Rat) * L2.hi)) = N3.frac (74268588902827401533751404182888416351512330461414138050506080999074371394965844189414933866779353267113042725213464375978488076950716946827945560466567958594733636062207389773) (150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544044513095 : Int) * 150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000 ≤ (74268588902608796141348006860162567648516165048082604592242403366068544304520797913365110280077261526386478015697853940988073229749162777604422606153600369154383972235483172787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7851150297781921135946262391823542914717930128033033042945721106202327351643699068638966502076509898694306900038157789527959349561392925679272293178884039160892896891436531712 rfl
  have hInt115 : (74268588902608796141348006860162567648516165048082604592242403366068544304520797913365110280077261526386478015697853940988073229749162777604422606153600369154383972235483172787 : Int) * 1099511627776 < ((544044513095 : Int)+1) * 150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142245349366147137477568790763929326981454295544272024307994245428510548636778429918293157335052071440186622280885689315162699317017698298612614128760176696839107103108563468287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) / ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2))))) + ((q11EdgeS001G008082P07LogK : Rat) * L2.lo))) = N3.frac (544044513095) 1099511627776 := root129_rdn_cert (544044513095 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544044513097 : Int)-1) * 150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000 < (74268588902827401533751404182888416351512330461414138050506080999074371394965844189414933866779353267113042725213464375978488076950716946827945560466567958594733636062207389773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98113821475923477665209514058482874916851908301430728574365442479920258618410145174162400095298445243918803577716766288936443642977387187338859881929551031896821925007325134847 rfl
  have hInt119 : (74268588902827401533751404182888416351512330461414138050506080999074371394965844189414933866779353267113042725213464375978488076950716946827945560466567958594733636062207389773 : Int) * 1099511627776 ≤ (544044513097 : Int) * 150096499663929058613515053155752869896172225672305057350939966534712875988422128986932123837128581338880929180923847104690658666579091224291886421939060736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51982678188005580948305539097269994979320317370874328776574524054792617370011983812769723741830136094962125603207080815754215023601704036953026540009509704103178074992674865152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) / ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2))))) + ((q11EdgeS001G008082P07LogUp - q11EdgeS001G008082P07LogDown) / q11EdgeS001G008082P07LogDown)) + ((q11EdgeS001G008082P07LogK : Rat) * L2.hi))) = N3.frac (544044513097) 1099511627776 := root129_rup_cert (544044513097 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G008082P07LogPositive.lo = N3.frac (544044513095) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G008082P07LogPositive.hi = N3.frac (544044513097) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544044513095 : Int) * 1099511627776 = (544044513095 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) / ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2))))) + ((q11EdgeS001G008082P07LogK : Rat) * L2.lo))) = q11EdgeS001G008082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544044513097 : Int) * 1099511627776 = (544044513097 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G008082P07LogY * q11EdgeS001G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P07LogY) * q11EdgeS001G008082P07LogP6) / ((1 : Rat) - (q11EdgeS001G008082P07LogY ^ 2))))) + ((q11EdgeS001G008082P07LogUp - q11EdgeS001G008082P07LogDown) / q11EdgeS001G008082P07LogDown)) + ((q11EdgeS001G008082P07LogK : Rat) * L2.hi))) = q11EdgeS001G008082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G008082P07LogValue : QI := ⟨((544044513095 : Rat) / 1099511627776), ((544044513097 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082P07LogValue_exact : logI q11EdgeS001G008082P07LogArgument = q11EdgeS001G008082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082P07LogArgument q11EdgeS001G008082P07LogK q11EdgeS001G008082P07LogPositive q11EdgeS001G008082P07LogValue q11EdgeS001G008082P07LogK_exact q11EdgeS001G008082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P07LogArgument = N3.frac (40154442234861261961026817756993361946809) (24481738518900796142637077442223594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24481738518900796142637077442223594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24481738518900796142637077442223594140624 rfl
  have hInt7 : (0 : Int) * 24481738518900796142637077442223594140625 < (40154442234861261961026817756993361946809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40154442234861261961026817756993361946808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P07LogPositive.lo = N3.frac (544044513095) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G008082P07LogPositive.hi = N3.frac (544044513097) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G008082P07LogValue.lo = N3.frac (544044513095) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G008082P07LogValue.hi = N3.frac (544044513097) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544044513095 : Int) * 1099511627776 = (544044513095 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G008082P07LogPositive.lo = q11EdgeS001G008082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544044513097 : Int) * 1099511627776 = (544044513097 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G008082P07LogPositive.hi = q11EdgeS001G008082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082P07AtanMagnitude : Rat := ((199942779646007517803 : Rat) / 13316422278125000000)
def q11EdgeS001G008082P07AtanReduced : Rat := ((13316422278125000000 : Rat) / 199942779646007517803)
def q11EdgeS001G008082P07AtanRatio : Rat := ((13316422278125000000 : Rat) / 199942779646007517803)
def q11EdgeS001G008082P07AtanDown : Rat := ((9153594569 : Rat) / 137438953472)
def q11EdgeS001G008082P07AtanUp : Rat := ((73228756553 : Rat) / 1099511627776)
def q11EdgeS001G008082P07AtanIndex : Nat := 0
theorem q11EdgeS001G008082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082P07AtanArgument = q11EdgeS001G008082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082P07AtanArgument = N3.frac (199942779646007517803) (13316422278125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13316422278125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13316422278124999999 rfl
  have hInt5 : (0 : Int) * 13316422278125000000 ≤ (199942779646007517803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199942779646007517803 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082P07AtanMagnitude = N3.frac (199942779646007517803) (13316422278125000000) := rfl
  have hInt8 : (13316422278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13316422278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199942779646007517803 : Int) * 13316422278125000000 = (199942779646007517803 : Int) * 13316422278125000000 := rfl
  have hBridge11 : q11EdgeS001G008082P07AtanArgument = q11EdgeS001G008082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082P07AtanMagnitude = q11EdgeS001G008082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G008082P07AtanMagnitude = N3.frac (199942779646007517803) (13316422278125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13316422278125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13316422278124999999 rfl
  have hInt5 : (1 : Int) * 13316422278125000000 < (199942779646007517803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186626357367882517802 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13316422278125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199942779646007517803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199942779646007517803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13316422278125000000 * (199942779646007517803 : Int) = (13316422278125000000 : Int) * 1 * (199942779646007517803 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082P07AtanMagnitude) = N3.frac (13316422278125000000) (199942779646007517803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082P07AtanReduced = N3.frac (13316422278125000000) (199942779646007517803) := rfl
  have hInt14 : (199942779646007517803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199942779646007517803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13316422278125000000 : Int) * 199942779646007517803 = (13316422278125000000 : Int) * 199942779646007517803 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082P07AtanMagnitude) = q11EdgeS001G008082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082P07AtanIndex_exact : atIdx q11EdgeS001G008082P07AtanReduced = q11EdgeS001G008082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G008082P07AtanReduced = N3.frac (13316422278125000000) (199942779646007517803) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (199942779646007517803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199942779646007517802 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13316422278125000000 : Int) * 8 < (1 : Int) * 199942779646007517803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93411401421007517802 rfl
  have hBridge13 : q11EdgeS001G008082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082P07AtanIndex]
theorem q11EdgeS001G008082P07AtanRatio_exact : (q11EdgeS001G008082P07AtanReduced - (q11EdgeS001G008082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082P07AtanReduced * ((q11EdgeS001G008082P07AtanIndex : Rat) / 4)) = q11EdgeS001G008082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G008082P07AtanReduced = N3.frac (13316422278125000000) (199942779646007517803) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199942779646007517803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199942779646007517803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13316422278125000000 : Int) * 1 - (0 : Int) * 199942779646007517803) * (199942779646007517803 : Int) = (13316422278125000000 : Int) * 199942779646007517803 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082P07AtanReduced - ((q11EdgeS001G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (13316422278125000000) (199942779646007517803) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199942779646007517803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13316422278125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 199942779646007517803 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082P07AtanReduced * ((q11EdgeS001G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082P07AtanReduced * ((q11EdgeS001G008082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (199942779646007517803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199942779646007517803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13316422278125000000 : Int) * 1 * (199942779646007517803 : Int) = (13316422278125000000 : Int) * 199942779646007517803 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P07AtanReduced - ((q11EdgeS001G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P07AtanReduced * ((q11EdgeS001G008082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13316422278125000000) (199942779646007517803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082P07AtanRatio = N3.frac (13316422278125000000) (199942779646007517803) := rfl
  have hInt35 : (199942779646007517803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (199942779646007517803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13316422278125000000 : Int) * 199942779646007517803 = (13316422278125000000 : Int) * 199942779646007517803 := rfl
  have hBridge38 : ((q11EdgeS001G008082P07AtanReduced - ((q11EdgeS001G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P07AtanReduced * ((q11EdgeS001G008082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082P07AtanDown_exact : rdn q11EdgeS001G008082P07AtanRatio = q11EdgeS001G008082P07AtanDown := by
  have hBridge1 : q11EdgeS001G008082P07AtanRatio = N3.frac (13316422278125000000) (199942779646007517803) := rfl
  have hInt2 : 0 < (199942779646007517803 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73228756552 : Int) * 199942779646007517803 ≤ (13316422278125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146143687242307104744 rfl
  have hInt4 : (13316422278125000000 : Int) * 1099511627776 < ((73228756552 : Int)+1) * 199942779646007517803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53799092403700413058 rfl
  have hBridge5 : (rdn q11EdgeS001G008082P07AtanRatio) = N3.frac (73228756552) 1099511627776 := root129_rdn_cert (73228756552 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73228756552 : Int) * 137438953472 = (9153594569 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082P07AtanRatio) = q11EdgeS001G008082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082P07AtanUp_exact : rup q11EdgeS001G008082P07AtanRatio = q11EdgeS001G008082P07AtanUp := by
  have hBridge1 : q11EdgeS001G008082P07AtanRatio = N3.frac (13316422278125000000) (199942779646007517803) := rfl
  have hInt2 : 0 < (199942779646007517803 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73228756553 : Int)-1) * 199942779646007517803 < (13316422278125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146143687242307104743 rfl
  have hInt4 : (13316422278125000000 : Int) * 1099511627776 ≤ (73228756553 : Int) * 199942779646007517803 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53799092403700413059 rfl
  have hBridge5 : (rup q11EdgeS001G008082P07AtanRatio) = N3.frac (73228756553) 1099511627776 := root129_rup_cert (73228756553 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P07AtanUp = N3.frac (73228756553) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73228756553 : Int) * 1099511627776 = (73228756553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082P07AtanRatio) = q11EdgeS001G008082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082P07AtanH0 : Rat := ((1188673798929413535363847860533477862425883434242535836349787056808856886545728916520890075444775401571704340320771 : Rat) / (495 * 2 ^ 370))
def q11EdgeS001G008082P07AtanH1 : Rat := ((20951201569495384080687658192725881541571925159175028932508505090140796393648510305616450669 : Rat) / (495 * 2 ^ 296))
def q11EdgeS001G008082P07AtanH2 : Rat := ((665151826151431189173827599857152791375578849696666846952993609957411 : Rat) / (495 * 2 ^ 222))
def q11EdgeS001G008082P07AtanH3 : Rat := ((35202953543650571118671796760525650857872495519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G008082P07AtanH4 : Rat := ((207030030604461752740775 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G008082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P07AtanP1 : Rat := ((83788293533626295761 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G008082P07AtanP2 : Rat := ((7020478133277122128211675473606246569121 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G008082P07AtanP3 : Rat := ((588233882577428299807154179567435252455711781403854275796081 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G008082P07AtanP4 : Rat := ((49287113219822225371637776789434713680867655334967450006890164641036983430712641 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G008082P07AtanP5 : Rat := ((4129683109887537683597567775508533512263037142096302259516115136446199076108681680848533217267414801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G008082P07AtanP6 : Rat := ((346019100612115705077867750257135770199574005326103186353307866355288139472291819170525709432916806739299055826294958561 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G008082P07AtanH6_exact : hsum (-q11EdgeS001G008082P07AtanDown ^ 2) 6 0 = q11EdgeS001G008082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge8 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (-83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082P07AtanH5_exact : hsum (-q11EdgeS001G008082P07AtanDown ^ 2) 5 1 = q11EdgeS001G008082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge8 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (-83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-83788293533626295761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH6)) = q11EdgeS001G008082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P07AtanDown ^ 2) 5 0 q11EdgeS001G008082P07AtanH6 q11EdgeS001G008082P07AtanH5 q11EdgeS001G008082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1c83126828adb13d : q11EdgeS001G008082P07AtanH4 = N3.frac (207030030604461752740775) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanH4_exact : hsum (-q11EdgeS001G008082P07AtanDown ^ 2) 4 2 = q11EdgeS001G008082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge8 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (-83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P07AtanH4 = N3.frac (207030030604461752740775) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1c83126828adb13d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-83788293533626295761 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-83788293533626295761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH5) = N3.frac (-83788293533626295761) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-83788293533626295761 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207030030604461752740775 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH5)) = N3.frac (207030030604461752740775) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207030030604461752740775 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207030030604461752740775 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH5)) = q11EdgeS001G008082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P07AtanDown ^ 2) 4 1 q11EdgeS001G008082P07AtanH5 q11EdgeS001G008082P07AtanH4 q11EdgeS001G008082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a64d403de6062af : q11EdgeS001G008082P07AtanH3 = N3.frac (35202953543650571118671796760525650857872495519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanH3_exact : hsum (-q11EdgeS001G008082P07AtanDown ^ 2) 3 3 = q11EdgeS001G008082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge8 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (-83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P07AtanH3 = N3.frac (35202953543650571118671796760525650857872495519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9a64d403de6062af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P07AtanH4 = N3.frac (207030030604461752740775) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1c83126828adb13d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-83788293533626295761 : Int) * (207030030604461752740775 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-17346692974562276788682997621336252514354775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH4) = N3.frac (-17346692974562276788682997621336252514354775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-17346692974562276788682997621336252514354775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35202953543650571118671796760525650857872495519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH4)) = N3.frac (35202953543650571118671796760525650857872495519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35202953543650571118671796760525650857872495519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35202953543650571118671796760525650857872495519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH4)) = q11EdgeS001G008082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P07AtanDown ^ 2) 3 2 q11EdgeS001G008082P07AtanH4 q11EdgeS001G008082P07AtanH3 q11EdgeS001G008082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd2c31c13b776570 : q11EdgeS001G008082P07AtanH2 = N3.frac (665151826151431189173827599857152791375578849696666846952993609957411) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanH2_exact : hsum (-q11EdgeS001G008082P07AtanDown ^ 2) 2 4 = q11EdgeS001G008082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge8 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (-83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P07AtanH2 = N3.frac (665151826151431189173827599857152791375578849696666846952993609957411) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bd2c31c13b776570
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P07AtanH3 = N3.frac (35202953543650571118671796760525650857872495519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9a64d403de6062af
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-83788293533626295761 : Int) * (35202953543650571118671796760525650857872495519 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-421370772109429148836204709316613559388094952242464390864148742137 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH3) = N3.frac (-421370772109429148836204709316613559388094952242464390864148742137) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-421370772109429148836204709316613559388094952242464390864148742137 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (665151826151431189173827599857152791375578849696666846952993609957411 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH3)) = N3.frac (665151826151431189173827599857152791375578849696666846952993609957411) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (665151826151431189173827599857152791375578849696666846952993609957411 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (665151826151431189173827599857152791375578849696666846952993609957411 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH3)) = q11EdgeS001G008082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P07AtanDown ^ 2) 2 3 q11EdgeS001G008082P07AtanH3 q11EdgeS001G008082P07AtanH2 q11EdgeS001G008082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_004a03f35c0a7b7c : q11EdgeS001G008082P07AtanH1 = N3.frac (20951201569495384080687658192725881541571925159175028932508505090140796393648510305616450669) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanH1_exact : hsum (-q11EdgeS001G008082P07AtanDown ^ 2) 1 5 = q11EdgeS001G008082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge8 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (-83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P07AtanH1 = N3.frac (20951201569495384080687658192725881541571925159175028932508505090140796393648510305616450669) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_004a03f35c0a7b7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P07AtanH2 = N3.frac (665151826151431189173827599857152791375578849696666846952993609957411) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bd2c31c13b776570
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-83788293533626295761 : Int) * (665151826151431189173827599857152791375578849696666846952993609957411 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-55731936454003683955687968995830744271342650504938652176693293826260760160899476899834771 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH2) = N3.frac (-55731936454003683955687968995830744271342650504938652176693293826260760160899476899834771) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-55731936454003683955687968995830744271342650504938652176693293826260760160899476899834771 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20951201569495384080687658192725881541571925159175028932508505090140796393648510305616450669 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH2)) = N3.frac (20951201569495384080687658192725881541571925159175028932508505090140796393648510305616450669) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20951201569495384080687658192725881541571925159175028932508505090140796393648510305616450669 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20951201569495384080687658192725881541571925159175028932508505090140796393648510305616450669 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH2)) = q11EdgeS001G008082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P07AtanDown ^ 2) 1 4 q11EdgeS001G008082P07AtanH2 q11EdgeS001G008082P07AtanH1 q11EdgeS001G008082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_53c94beb1c38e5c6 : q11EdgeS001G008082P07AtanH0 = N3.frac (1188673798929413535363847860533477862425883434242535836349787056808856886545728916520890075444775401571704340320771) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanH0_exact : hsum (-q11EdgeS001G008082P07AtanDown ^ 2) 0 6 = q11EdgeS001G008082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge8 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (-83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P07AtanH0 = N3.frac (1188673798929413535363847860533477862425883434242535836349787056808856886545728916520890075444775401571704340320771) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_53c94beb1c38e5c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P07AtanH1 = N3.frac (20951201569495384080687658192725881541571925159175028932508505090140796393648510305616450669) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_004a03f35c0a7b7c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-83788293533626295761 : Int) * (20951201569495384080687658192725881541571925159175028932508505090140796393648510305616450669 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-1755465426987051188772064367101290010302536148113339714324590841389224104363811301989672856496158621122860314109 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH1) = N3.frac (-1755465426987051188772064367101290010302536148113339714324590841389224104363811301989672856496158621122860314109) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-1755465426987051188772064367101290010302536148113339714324590841389224104363811301989672856496158621122860314109 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1188673798929413535363847860533477862425883434242535836349787056808856886545728916520890075444775401571704340320771 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH1)) = N3.frac (1188673798929413535363847860533477862425883434242535836349787056808856886545728916520890075444775401571704340320771) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1188673798929413535363847860533477862425883434242535836349787056808856886545728916520890075444775401571704340320771 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1188673798929413535363847860533477862425883434242535836349787056808856886545728916520890075444775401571704340320771 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P07AtanDown ^ 2)) * q11EdgeS001G008082P07AtanH1)) = q11EdgeS001G008082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P07AtanDown ^ 2) 0 5 q11EdgeS001G008082P07AtanH1 q11EdgeS001G008082P07AtanH0 q11EdgeS001G008082P07AtanH1_exact hBridge33
theorem q11EdgeS001G008082P07AtanP0_exact : (q11EdgeS001G008082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G008082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5becadc3a3685880 : q11EdgeS001G008082P07AtanP1 = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanP1_exact : (q11EdgeS001G008082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G008082P07AtanP1 = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5becadc3a3685880
  have hBridge2 : q11EdgeS001G008082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge10 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (83788293533626295761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P07AtanP0 * (q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83788293533626295761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (83788293533626295761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P07AtanP0 * (q11EdgeS001G008082P07AtanDown ^ 2)) = q11EdgeS001G008082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07AtanDown ^ 2) 0 q11EdgeS001G008082P07AtanP0 q11EdgeS001G008082P07AtanP1 q11EdgeS001G008082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5392c879a0569f5 : q11EdgeS001G008082P07AtanP2 = N3.frac (7020478133277122128211675473606246569121) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanP2_exact : (q11EdgeS001G008082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G008082P07AtanP2 = N3.frac (7020478133277122128211675473606246569121) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f5392c879a0569f5
  have hBridge2 : q11EdgeS001G008082P07AtanP1 = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5becadc3a3685880
  have hBridge3 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge10 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83788293533626295761 : Int) * (83788293533626295761 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (7020478133277122128211675473606246569121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P07AtanP1 * (q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (7020478133277122128211675473606246569121) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7020478133277122128211675473606246569121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (7020478133277122128211675473606246569121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P07AtanP1 * (q11EdgeS001G008082P07AtanDown ^ 2)) = q11EdgeS001G008082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07AtanDown ^ 2) 1 q11EdgeS001G008082P07AtanP1 q11EdgeS001G008082P07AtanP2 q11EdgeS001G008082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cbb076d3dbc4ae86 : q11EdgeS001G008082P07AtanP3 = N3.frac (588233882577428299807154179567435252455711781403854275796081) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanP3_exact : (q11EdgeS001G008082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G008082P07AtanP3 = N3.frac (588233882577428299807154179567435252455711781403854275796081) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cbb076d3dbc4ae86
  have hBridge2 : q11EdgeS001G008082P07AtanP2 = N3.frac (7020478133277122128211675473606246569121) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f5392c879a0569f5
  have hBridge3 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge10 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7020478133277122128211675473606246569121 : Int) * (83788293533626295761 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (588233882577428299807154179567435252455711781403854275796081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P07AtanP2 * (q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (588233882577428299807154179567435252455711781403854275796081) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (588233882577428299807154179567435252455711781403854275796081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (588233882577428299807154179567435252455711781403854275796081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P07AtanP2 * (q11EdgeS001G008082P07AtanDown ^ 2)) = q11EdgeS001G008082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07AtanDown ^ 2) 2 q11EdgeS001G008082P07AtanP2 q11EdgeS001G008082P07AtanP3 q11EdgeS001G008082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b72720022f7410e : q11EdgeS001G008082P07AtanP4 = N3.frac (49287113219822225371637776789434713680867655334967450006890164641036983430712641) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanP4_exact : (q11EdgeS001G008082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G008082P07AtanP4 = N3.frac (49287113219822225371637776789434713680867655334967450006890164641036983430712641) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4b72720022f7410e
  have hBridge2 : q11EdgeS001G008082P07AtanP3 = N3.frac (588233882577428299807154179567435252455711781403854275796081) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cbb076d3dbc4ae86
  have hBridge3 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge10 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (588233882577428299807154179567435252455711781403854275796081 : Int) * (83788293533626295761 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (49287113219822225371637776789434713680867655334967450006890164641036983430712641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P07AtanP3 * (q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (49287113219822225371637776789434713680867655334967450006890164641036983430712641) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49287113219822225371637776789434713680867655334967450006890164641036983430712641 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (49287113219822225371637776789434713680867655334967450006890164641036983430712641 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P07AtanP3 * (q11EdgeS001G008082P07AtanDown ^ 2)) = q11EdgeS001G008082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07AtanDown ^ 2) 3 q11EdgeS001G008082P07AtanP3 q11EdgeS001G008082P07AtanP4 q11EdgeS001G008082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4ba71d2ad481781f : q11EdgeS001G008082P07AtanP5 = N3.frac (4129683109887537683597567775508533512263037142096302259516115136446199076108681680848533217267414801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanP5_exact : (q11EdgeS001G008082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G008082P07AtanP5 = N3.frac (4129683109887537683597567775508533512263037142096302259516115136446199076108681680848533217267414801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4ba71d2ad481781f
  have hBridge2 : q11EdgeS001G008082P07AtanP4 = N3.frac (49287113219822225371637776789434713680867655334967450006890164641036983430712641) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4b72720022f7410e
  have hBridge3 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge10 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49287113219822225371637776789434713680867655334967450006890164641036983430712641 : Int) * (83788293533626295761 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (4129683109887537683597567775508533512263037142096302259516115136446199076108681680848533217267414801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P07AtanP4 * (q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (4129683109887537683597567775508533512263037142096302259516115136446199076108681680848533217267414801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4129683109887537683597567775508533512263037142096302259516115136446199076108681680848533217267414801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (4129683109887537683597567775508533512263037142096302259516115136446199076108681680848533217267414801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P07AtanP4 * (q11EdgeS001G008082P07AtanDown ^ 2)) = q11EdgeS001G008082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07AtanDown ^ 2) 4 q11EdgeS001G008082P07AtanP4 q11EdgeS001G008082P07AtanP5 q11EdgeS001G008082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_58a204e7fec2540c : q11EdgeS001G008082P07AtanP6 = N3.frac (346019100612115705077867750257135770199574005326103186353307866355288139472291819170525709432916806739299055826294958561) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanP6_exact : (q11EdgeS001G008082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G008082P07AtanP6 = N3.frac (346019100612115705077867750257135770199574005326103186353307866355288139472291819170525709432916806739299055826294958561) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_58a204e7fec2540c
  have hBridge2 : q11EdgeS001G008082P07AtanP5 = N3.frac (4129683109887537683597567775508533512263037142096302259516115136446199076108681680848533217267414801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4ba71d2ad481781f
  have hBridge3 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9153594569 : Int) * (9153594569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (83788293533626295761 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P07AtanDown ^ 2) = (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanDown) := pow_two q11EdgeS001G008082P07AtanDown
  have hBridge10 : (q11EdgeS001G008082P07AtanDown ^ 2) = N3.frac (83788293533626295761) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4129683109887537683597567775508533512263037142096302259516115136446199076108681680848533217267414801 : Int) * (83788293533626295761 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (346019100612115705077867750257135770199574005326103186353307866355288139472291819170525709432916806739299055826294958561 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P07AtanP5 * (q11EdgeS001G008082P07AtanDown ^ 2)) = N3.frac (346019100612115705077867750257135770199574005326103186353307866355288139472291819170525709432916806739299055826294958561) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (346019100612115705077867750257135770199574005326103186353307866355288139472291819170525709432916806739299055826294958561 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (346019100612115705077867750257135770199574005326103186353307866355288139472291819170525709432916806739299055826294958561 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P07AtanP5 * (q11EdgeS001G008082P07AtanDown ^ 2)) = q11EdgeS001G008082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P07AtanDown ^ 2) 5 q11EdgeS001G008082P07AtanP5 q11EdgeS001G008082P07AtanP6 q11EdgeS001G008082P07AtanP5_exact hBridge19
def q11EdgeS001G008082P07AtanSeries : QI := ⟨((2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753 : Rat) / (6435 * 2 ^ 481)), ((2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS001G008082P07AtanShifted : QI := ⟨((2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753 : Rat) / (6435 * 2 ^ 481)), ((2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS001G008082P07AtanPositive : QI := ⟨((1152760510251353541509660936849359648038243729888757835014414726233633164539434366973173947810242035892926171693345871244425034355154737478950986857703698340809877 : Rat) / (122737884521484375 * 2 ^ 481)), ((1152760510252050559504059320480933506978076925195944168520559932417179653403467490352095658767809130668803856731994292210004673807892443137320895977595097746469739 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS001G008082P07AtanValue : QI := ⟨((206748507043 : Rat) / 137438953472), ((826994028173 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b6891491846f8eaa : q11EdgeS001G008082P07AtanSeries.lo = N3.frac (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e50515588406ffb : q11EdgeS001G008082P07AtanSeries.hi = N3.frac (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanSeries_exact : atser q11EdgeS001G008082P07AtanRatio = q11EdgeS001G008082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082P07AtanRatio q11EdgeS001G008082P07AtanDown q11EdgeS001G008082P07AtanUp q11EdgeS001G008082P07AtanH0 q11EdgeS001G008082P07AtanP6 q11EdgeS001G008082P07AtanSeries
    q11EdgeS001G008082P07AtanDown_exact q11EdgeS001G008082P07AtanUp_exact q11EdgeS001G008082P07AtanH0_exact q11EdgeS001G008082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P07AtanDown = N3.frac (9153594569) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G008082P07AtanUp = N3.frac (73228756553) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082P07AtanH0 = N3.frac (1188673798929413535363847860533477862425883434242535836349787056808856886545728916520890075444775401571704340320771) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_53c94beb1c38e5c6
  have hBridge7 : q11EdgeS001G008082P07AtanP6 = N3.frac (346019100612115705077867750257135770199574005326103186353307866355288139472291819170525709432916806739299055826294958561) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_58a204e7fec2540c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (9153594569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9153594569 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (9153594569 : Int) * (1188673798929413535363847860533477862425883434242535836349787056808856886545728916520890075444775401571704340320771 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (10880638030192877751661607215121512404183295768709544660399283587512046867783233380411873769637296375251546913633937143492699 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanH0) = N3.frac (10880638030192877751661607215121512404183295768709544660399283587512046867783233380411873769637296375251546913633937143492699) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9153594569 : Int) * (346019100612115705077867750257135770199574005326103186353307866355288139472291819170525709432916806739299055826294958561 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (3167318560133326893600375960853966339594452661266595200537233800654743337903684921942454218740019351997670436278401340076049655209 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanP6) = N3.frac (3167318560133326893600375960853966339594452661266595200537233800654743337903684921942454218740019351997670436278401340076049655209) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3167318560133326893600375960853966339594452661266595200537233800654743337903684921942454218740019351997670436278401340076049655209 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (3167318560133326893600375960853966339594452661266595200537233800654743337903684921942454218740019351997670436278401340076049655209 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanP6) / (13 : Rat)) = N3.frac (3167318560133326893600375960853966339594452661266595200537233800654743337903684921942454218740019351997670436278401340076049655209) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((10880638030192877751661607215121512404183295768709544660399283587512046867783233380411873769637296375251546913633937143492699 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (3167318560133326893600375960853966339594452661266595200537233800654743337903684921942454218740019351997670436278401340076049655209 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanH0) - ((q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanP6) / (13 : Rat))) = N3.frac (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((10880638030192877751661607215121512404183295768709544660399283587512046867783233380411873769637296375251546913633937143492699 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (3167318560133326893600375960853966339594452661266595200537233800654743337903684921942454218740019351997670436278401340076049655209 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2671882737993023090895969842348580452523551594942370002940068300519648786367283340670464148088179031987798439915243346737363993812707155603461214663 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanH0) + ((q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanP6) / (13 : Rat))) = N3.frac (2671882737993023090895969842348580452523551594942370002940068300519648786367283340670464148088179031987798439915243346737363993812707155603461214663) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((73228756553 : Int) * 137438953472 - (9153594569 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G008082P07AtanUp - q11EdgeS001G008082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2671882737993023090895969842348580452523551594942370002940068300519648786367283340670464148088179031987798439915243346737363993812707155603461214663 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanH0) + ((q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P07AtanUp - q11EdgeS001G008082P07AtanDown)) = N3.frac (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082P07AtanSeries.lo = N3.frac (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b6891491846f8eaa
  have hBridge52 : q11EdgeS001G008082P07AtanSeries.hi = N3.frac (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9e50515588406ffb
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanH0) - ((q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanP6) / (13 : Rat))) = q11EdgeS001G008082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanH0) + ((q11EdgeS001G008082P07AtanDown * q11EdgeS001G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P07AtanUp - q11EdgeS001G008082P07AtanDown)) = q11EdgeS001G008082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6a5de032a4e5c4db : q11EdgeS001G008082P07AtanShifted.lo = N3.frac (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35343137626f57d9 : q11EdgeS001G008082P07AtanShifted.hi = N3.frac (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanShifted_exact : atanS q11EdgeS001G008082P07AtanReduced = q11EdgeS001G008082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082P07AtanReduced q11EdgeS001G008082P07AtanRatio q11EdgeS001G008082P07AtanIndex q11EdgeS001G008082P07AtanSeries q11EdgeS001G008082P07AtanShifted
    q11EdgeS001G008082P07AtanIndex_exact q11EdgeS001G008082P07AtanRatio_exact q11EdgeS001G008082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P07AtanSeries.lo = N3.frac (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b6891491846f8eaa
  have hBridge5 : q11EdgeS001G008082P07AtanSeries.hi = N3.frac (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9e50515588406ffb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082P07AtanSeries.lo) = N3.frac (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082P07AtanSeries.hi) = N3.frac (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082P07AtanShifted.lo = N3.frac (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6a5de032a4e5c4db
  have hBridge17 : q11EdgeS001G008082P07AtanShifted.hi = N3.frac (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_35343137626f57d9
  have hInt18 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082P07AtanSeries.lo) = q11EdgeS001G008082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082P07AtanSeries.hi) = q11EdgeS001G008082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ffbecc72929cb1dd : q11EdgeS001G008082P07AtanPositive.lo = N3.frac (1152760510251353541509660936849359648038243729888757835014414726233633164539434366973173947810242035892926171693345871244425034355154737478950986857703698340809877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f31c23be557e76e : q11EdgeS001G008082P07AtanPositive.hi = N3.frac (1152760510252050559504059320480933506978076925195944168520559932417179653403467490352095658767809130668803856731994292210004673807892443137320895977595097746469739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P07AtanPositive_exact : atanP q11EdgeS001G008082P07AtanMagnitude = q11EdgeS001G008082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082P07AtanMagnitude q11EdgeS001G008082P07AtanReduced q11EdgeS001G008082P07AtanShifted q11EdgeS001G008082P07AtanPositive
    q11EdgeS001G008082P07AtanReduced_exact q11EdgeS001G008082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P07AtanMagnitude = N3.frac (199942779646007517803) (13316422278125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13316422278125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13316422278124999999 rfl
  have hInt7 : (1 : Int) * 13316422278125000000 < (199942779646007517803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186626357367882517802 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082P07AtanShifted.lo = N3.frac (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6a5de032a4e5c4db
  have hBridge24 : q11EdgeS001G008082P07AtanShifted.hi = N3.frac (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_35343137626f57d9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (2671882738029563772074424766885181223646671197899914394783997142065831516302653761131477551499148089888916162918239493819679016117412586552524771783 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1152760510251353541509660936849359648038243729888757835014414726233633164539434366973173947810242035892926171693345871244425034355154737478950986857703698340809877 : Int) * 100000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P07AtanShifted.hi) = N3.frac (1152760510251353541509660936849359648038243729888757835014414726233633164539434366973173947810242035892926171693345871244425034355154737478950986857703698340809877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (2671882737993019955250595310354955788151350349515693804431933646590400254505820692474559623440106308958121887296084869043632078195380480314302557753 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1152760510252050559504059320480933506978076925195944168520559932417179653403467490352095658767809130668803856731994292210004673807892443137320895977595097746469739 : Int) * 200000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P07AtanShifted.lo) = N3.frac (1152760510252050559504059320480933506978076925195944168520559932417179653403467490352095658767809130668803856731994292210004673807892443137320895977595097746469739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082P07AtanPositive.lo = N3.frac (1152760510251353541509660936849359648038243729888757835014414726233633164539434366973173947810242035892926171693345871244425034355154737478950986857703698340809877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ffbecc72929cb1dd
  have hBridge46 : q11EdgeS001G008082P07AtanPositive.hi = N3.frac (1152760510252050559504059320480933506978076925195944168520559932417179653403467490352095658767809130668803856731994292210004673807892443137320895977595097746469739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5f31c23be557e76e
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1152760510251353541509660936849359648038243729888757835014414726233633164539434366973173947810242035892926171693345871244425034355154737478950986857703698340809877 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1152760510251353541509660936849359648038243729888757835014414726233633164539434366973173947810242035892926171693345871244425034355154737478950986857703698340809877 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P07AtanShifted.hi) = q11EdgeS001G008082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1152760510252050559504059320480933506978076925195944168520559932417179653403467490352095658767809130668803856731994292210004673807892443137320895977595097746469739 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1152760510252050559504059320480933506978076925195944168520559932417179653403467490352095658767809130668803856731994292210004673807892443137320895977595097746469739 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P07AtanShifted.lo) = q11EdgeS001G008082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082P07AtanValue_exact : atanI q11EdgeS001G008082P07AtanArgument = q11EdgeS001G008082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082P07AtanArgument q11EdgeS001G008082P07AtanMagnitude q11EdgeS001G008082P07AtanPositive q11EdgeS001G008082P07AtanValue
    q11EdgeS001G008082P07AtanMagnitude_exact q11EdgeS001G008082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P07AtanArgument = N3.frac (199942779646007517803) (13316422278125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13316422278125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13316422278124999999 rfl
  have hInt7 : (0 : Int) * 13316422278125000000 ≤ (199942779646007517803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199942779646007517803 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P07AtanPositive.lo = N3.frac (1152760510251353541509660936849359648038243729888757835014414726233633164539434366973173947810242035892926171693345871244425034355154737478950986857703698340809877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ffbecc72929cb1dd
  have hBridge10 : q11EdgeS001G008082P07AtanPositive.hi = N3.frac (1152760510252050559504059320480933506978076925195944168520559932417179653403467490352095658767809130668803856731994292210004673807892443137320895977595097746469739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5f31c23be557e76e
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1653988056344 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1152760510251353541509660936849359648038243729888757835014414726233633164539434366973173947810242035892926171693345871244425034355154737478950986857703698340809877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 581341309445488137050796273930186230161808132185366992932725976433720094559837304843011863430487747374543203246395732462153865726328947032471048199138270408343552 rfl
  have hInt13 : (1152760510251353541509660936849359648038243729888757835014414726233633164539434366973173947810242035892926171693345871244425034355154737478950986857703698340809877 : Int) * 1099511627776 < ((1653988056344 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 184972316702102881967017529693738985654393232257423586129876068060499385546714505058193953723960602937250555213315404101422173530576422380751351800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS001G008082P07AtanPositive.lo) = N3.frac (1653988056344) 1099511627776 := root129_rdn_cert (1653988056344 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1653988056346 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1152760510252050559504059320480933506978076925195944168520559932417179653403467490352095658767809130668803856731994292210004673807892443137320895977595097746469739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 581407072908026754608070382012067232469376671625501363760464531402017241192937157563378088036578772981716251623239637941402394475288112768228749058772085415870463 rfl
  have hInt17 : (1152760510252050559504059320480933506978076925195944168520559932417179653403467490352095658767809130668803856731994292210004673807892443137320895977595097746469739 : Int) * 1099511627776 ≤ (1653988056346 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184906553239564264409743421611857983346824692817289215302137513092202238913614652337827729117869577330077506836471498622173644781617256644993650941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS001G008082P07AtanPositive.hi) = N3.frac (1653988056346) 1099511627776 := root129_rup_cert (1653988056346 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082P07AtanValue.lo = N3.frac (206748507043) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G008082P07AtanValue.hi = N3.frac (826994028173) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653988056344 : Int) * 137438953472 = (206748507043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082P07AtanPositive.lo) = q11EdgeS001G008082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653988056346 : Int) * 549755813888 = (826994028173 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082P07AtanPositive.hi) = q11EdgeS001G008082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082P07 : EV := ⟨⟨((-229163113193 : Rat) / 274877906944), ((-458326226385 : Rat) / 549755813888)⟩, ⟨((544044513095 : Rat) / 2199023255552), ((544044513097 : Rat) / 2199023255552)⟩, ⟨((206748507043 : Rat) / 137438953472), ((826994028173 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G008082P07AtU_exact : edge q11EdgeS001G008082P07U q11EdgeS001G008082Y = q11EdgeS001G008082P07 := by
  refine q11Edge082_exact q11EdgeS001G008082P07U q11EdgeS001G008082Y q11EdgeS001G008082P07LogArgument q11EdgeS001G008082P07AtanArgument q11EdgeS001G008082P07LogValue q11EdgeS001G008082P07AtanValue q11EdgeS001G008082P07
    q11EdgeS001G008082P07LogArgument_exact q11EdgeS001G008082P07AtanArgument_exact q11EdgeS001G008082P07LogValue_exact q11EdgeS001G008082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P07U = N3.frac (199942779646007517803) (156466413389266375625) := rfl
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
  have hInt17 : 0 < (156466413389266375625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156466413389266375624 rfl
  have hInt18 : (0 : Int) * 156466413389266375625 ≤ (199942779646007517803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199942779646007517803 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082P07LogValue.lo = N3.frac (544044513095) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G008082P07LogValue.hi = N3.frac (544044513097) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544044513095 : Int) * (2199023255552 : Int) = (544044513095 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.lo) = N3.frac (544044513095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544044513097 : Int) * (2199023255552 : Int) = (544044513097 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.hi) = N3.frac (544044513097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082P07AtanValue.lo = N3.frac (206748507043) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G008082P07AtanValue.hi = N3.frac (826994028173) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544044513095 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654978742457 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654978742457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156466413389266375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344073281755809587579815198720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199942779646007517803 : Int) * (-1654978742457 : Int) * (344073281755809587579815198720000 : Int) = (-330901050021906577434376979461971 : Int) * 156466413389266375625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.lo) - (1 : Rat))) = N3.frac (-330901050021906577434376979461971) (344073281755809587579815198720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537614502743452480593461248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (206748507043 : Int) * (537614502743452480593461248 : Int) = (68828760628912216683359375 : Int) * 250346261422826201 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082P07AtanValue.lo) = N3.frac (68828760628912216683359375) (537614502743452480593461248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344073281755809587579815198720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537614502743452480593461248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344073281755809587579815198720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-330901050021906577434376979461971 : Int) * 537614502743452480593461248 + (68828760628912216683359375 : Int) * 344073281755809587579815198720000) * (344073281755809587579815198720000 : Int) = (-286850643219402758757026979461971 : Int) * 344073281755809587579815198720000 * 537614502743452480593461248 := rfl
  have hBridge57 : ((q11EdgeS001G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P07AtanValue.lo)) = N3.frac (-286850643219402758757026979461971) (344073281755809587579815198720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544044513097 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654978742455 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654978742455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156466413389266375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68814656351161917515963039744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199942779646007517803 : Int) * (-1654978742455 : Int) * (68814656351161917515963039744000 : Int) = (-66180210004301338375016992885273 : Int) * 156466413389266375625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.hi) - (1 : Rat))) = N3.frac (-66180210004301338375016992885273) (68814656351161917515963039744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (826994028173 : Int) * (2150458010973809922373844992 : Int) = (275315042515981777290390625 : Int) * 250346261422826201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082P07AtanValue.hi) = N3.frac (275315042515981777290390625) (2150458010973809922373844992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68814656351161917515963039744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68814656351161917515963039744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-66180210004301338375016992885273 : Int) * 2150458010973809922373844992 + (275315042515981777290390625 : Int) * 68814656351161917515963039744000) * (68814656351161917515963039744000 : Int) = (-57370128643789921501724492885273 : Int) * 68814656351161917515963039744000 * 2150458010973809922373844992 := rfl
  have hBridge77 : ((q11EdgeS001G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P07AtanValue.hi)) = N3.frac (-57370128643789921501724492885273) (68814656351161917515963039744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344073281755809587579815198720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-916652452772 : Int) * 344073281755809587579815198720000 ≤ (-286850643219402758757026979461971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16152828147576558592339952533504 rfl
  have hInt80 : (-286850643219402758757026979461971 : Int) * 1099511627776 < ((-916652452772 : Int)+1) * 344073281755809587579815198720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327920453608233028987475246186495 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P07AtanValue.lo))) = N3.frac (-916652452772) 1099511627776 := root129_rdn_cert (-916652452772 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68814656351161917515963039744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-916652452770 : Int)-1) * 68814656351161917515963039744000 < (-57370128643789921501724492885273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34064922630748364143908882481151 rfl
  have hInt84 : (-57370128643789921501724492885273 : Int) * 1099511627776 ≤ (-916652452770 : Int) * 68814656351161917515963039744000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34749733720413553372054157262848 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P07AtanValue.hi))) = N3.frac (-916652452770) 1099511627776 := root129_rup_cert (-916652452770 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082P07.g.lo = N3.frac (-229163113193) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-916652452772 : Int) * 274877906944 = (-229163113193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P07AtanValue.lo))) = q11EdgeS001G008082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082P07.g.hi = N3.frac (-458326226385) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-916652452770 : Int) * 549755813888 = (-458326226385 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P07AtanValue.hi))) = q11EdgeS001G008082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082P07.l.lo = N3.frac (544044513095) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544044513095 : Int) * 2199023255552 = (544044513095 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.lo) = q11EdgeS001G008082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082P07.l.hi = N3.frac (544044513097) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544044513097 : Int) * 2199023255552 = (544044513097 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P07LogValue.hi) = q11EdgeS001G008082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082P07.a.lo = N3.frac (206748507043) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206748507043 : Int) * 137438953472 = (206748507043 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G008082P07AtanValue.lo = q11EdgeS001G008082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082P07.a.hi = N3.frac (826994028173) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (826994028173 : Int) * 549755813888 = (826994028173 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G008082P07AtanValue.hi = q11EdgeS001G008082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082P07_exact : edge (q11EdgeS001G008082X - pinnedEdge 7) q11EdgeS001G008082Y = q11EdgeS001G008082P07 := by
  rw [q11EdgeS001G008082P07U_exact]
  exact q11EdgeS001G008082P07AtU_exact

end Li2Lean.P0.Q11Data
end
