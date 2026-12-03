/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G025.Coordinates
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
def q11EdgeS004G025082P03U : Rat := ((2042591098431433177071 : Rat) / 1487563082518791051250)
def q11EdgeS004G025082P03LogArgument : Rat := ((5729434096687318927745455464193576840139041 : Rat) / 2212843924472807554492084059857080126562500)
def q11EdgeS004G025082P03AtanArgument : Rat := ((2042591098431433177071 : Rat) / 1247900517387500000000)
theorem q11EdgeS004G025082P03U_exact : q11EdgeS004G025082X - pinnedEdge 3 = q11EdgeS004G025082P03U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1487563082518791051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 32 - (20 : Int) * 5950252330075164205000) * (1487563082518791051250 : Int) = (2042591098431433177071 : Int) * 5950252330075164205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G025082X - pinnedEdge 3) = N3.frac (2042591098431433177071) (1487563082518791051250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082P03U = N3.frac (2042591098431433177071) (1487563082518791051250) := rfl
  have hInt9 : (1487563082518791051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1487563082518791051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2042591098431433177071 : Int) * 1487563082518791051250 = (2042591098431433177071 : Int) * 1487563082518791051250 := rfl
  have hBridge12 : (q11EdgeS004G025082X - pinnedEdge 3) = q11EdgeS004G025082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082P03LogArgument_exact : q11EdgeS004G025082P03U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082P03LogArgument := by
  have hBridge1 : q11EdgeS004G025082P03U = N3.frac (2042591098431433177071) (1487563082518791051250) := rfl
  have hInt2 : (1487563082518791051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1487563082518791051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2212843924472807554492084059857080126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2042591098431433177071 : Int) * (2042591098431433177071 : Int) * (2212843924472807554492084059857080126562500 : Int) = (4172178395391328737920299214193576840139041 : Int) * 1487563082518791051250 * 1487563082518791051250 := rfl
  have hBridge6 : (q11EdgeS004G025082P03U * q11EdgeS004G025082P03U) = N3.frac (4172178395391328737920299214193576840139041) (2212843924472807554492084059857080126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03U ^ 2) = (q11EdgeS004G025082P03U * q11EdgeS004G025082P03U) := pow_two q11EdgeS004G025082P03U
  have hBridge8 : (q11EdgeS004G025082P03U ^ 2) = N3.frac (4172178395391328737920299214193576840139041) (2212843924472807554492084059857080126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt10 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998320413910000000 : Int) * (998320413910000000 : Int) * (1416220111662596834874933798308531281 : Int) = (996643648829433721488100000000000000 : Int) * 1190050466015032841 * 1190050466015032841 := rfl
  have hBridge14 : (q11EdgeS004G025082Y * q11EdgeS004G025082Y) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G025082Y ^ 2) = (q11EdgeS004G025082Y * q11EdgeS004G025082Y) := pow_two q11EdgeS004G025082Y
  have hBridge16 : (q11EdgeS004G025082Y ^ 2) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := hBridge15.trans hBridge14
  have hInt17 : (2212843924472807554492084059857080126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2212843924472807554492084059857080126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4172178395391328737920299214193576840139041 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 2212843924472807554492084059857080126562500) * (2212843924472807554492084059857080126562500 : Int) = (5729434096687318927745455464193576840139041 : Int) * 2212843924472807554492084059857080126562500 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082P03U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (5729434096687318927745455464193576840139041) (2212843924472807554492084059857080126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082P03LogArgument = N3.frac (5729434096687318927745455464193576840139041) (2212843924472807554492084059857080126562500) := rfl
  have hInt23 : (2212843924472807554492084059857080126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2212843924472807554492084059857080126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5729434096687318927745455464193576840139041 : Int) * 2212843924472807554492084059857080126562500 = (5729434096687318927745455464193576840139041 : Int) * 2212843924472807554492084059857080126562500 := rfl
  have hBridge26 : ((q11EdgeS004G025082P03U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082P03AtanArgument_exact : q11EdgeS004G025082P03U / q11EdgeS004G025082Y = q11EdgeS004G025082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G025082P03U = N3.frac (2042591098431433177071) (1487563082518791051250) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (1487563082518791051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1247900517387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2042591098431433177071 : Int) * 1190050466015032841 * (1247900517387500000000 : Int) = (2042591098431433177071 : Int) * 1487563082518791051250 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082P03U / q11EdgeS004G025082Y) = N3.frac (2042591098431433177071) (1247900517387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082P03AtanArgument = N3.frac (2042591098431433177071) (1247900517387500000000) := rfl
  have hInt10 : (1247900517387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1247900517387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2042591098431433177071 : Int) * 1247900517387500000000 = (2042591098431433177071 : Int) * 1247900517387500000000 := rfl
  have hBridge13 : (q11EdgeS004G025082P03U / q11EdgeS004G025082Y) = q11EdgeS004G025082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082P03LogK : Int := 1
def q11EdgeS004G025082P03LogDown : Rat := ((711706250519 : Rat) / 549755813888)
def q11EdgeS004G025082P03LogUp : Rat := ((1423412501039 : Rat) / 1099511627776)
def q11EdgeS004G025082P03LogY : Rat := ((161950436631 : Rat) / 1261462064407)
theorem q11EdgeS004G025082P03LogK_exact : logRed q11EdgeS004G025082P03LogArgument = q11EdgeS004G025082P03LogK := by
  have hBridge1 : q11EdgeS004G025082P03LogArgument = N3.frac (5729434096687318927745455464193576840139041) (2212843924472807554492084059857080126562500) := rfl
  have hInt2 : (2212843924472807554492084059857080126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-579404889569778898209108807995976612933939 : Int) * 5729434096687318927745455464193576840139041 + (1500179065217771745064258072871458622825653 : Int) * 2212843924472807554492084059857080126562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082P03LogArgument.num = (5729434096687318927745455464193576840139041 : Int) ∧ q11EdgeS004G025082P03LogArgument.den = (2212843924472807554492084059857080126562500 : Nat) := N3.canonical hInt2 (-579404889569778898209108807995976612933939) (1500179065217771745064258072871458622825653) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5729434096687318927745455464193576840139041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5729434096687318927745455464193576840139041 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5729434096687318927745455464193576840139041 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2212843924472807554492084059857080126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2212843924472807554492084059857080126562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2212843924472807554492084059857080126562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2212843924472807554492084059857080126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5729434096687318927745455464193576840139041 : Int) * 1 * (8851375697891230217968336239428320506250000 : Int) = (5729434096687318927745455464193576840139041 : Int) * 2212843924472807554492084059857080126562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082P03LogArgument / pow2z (2 : Int)) = N3.frac (5729434096687318927745455464193576840139041) (8851375697891230217968336239428320506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8851375697891230217968336239428320506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8851375697891230217968336239428320506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5729434096687318927745455464193576840139041 : Int) * 3 ≤ (4 : Int) * 8851375697891230217968336239428320506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18217200501502964088636978565132551504582877 rfl
  have hBridge42 : (q11EdgeS004G025082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (8851375697891230217968336239428320506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8851375697891230217968336239428320506249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (5729434096687318927745455464193576840139041 : Int) * 3 < (2 : Int) * 8851375697891230217968336239428320506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514449105720503652700306086275910492082876 rfl
  have hBridge46 : (q11EdgeS004G025082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G025082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5729434096687318927745455464193576840139041 : Int) - (Nat.log2 2212843924472807554492084059857080126562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G025082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G025082P03LogDown_exact : rdn (q11EdgeS004G025082P03LogArgument / pow2z q11EdgeS004G025082P03LogK) = q11EdgeS004G025082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P03LogArgument = N3.frac (5729434096687318927745455464193576840139041) (2212843924472807554492084059857080126562500) := rfl
  have hInt10 : (2212843924472807554492084059857080126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4425687848945615108984168119714160253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5729434096687318927745455464193576840139041 : Int) * 1 * (4425687848945615108984168119714160253125000 : Int) = (5729434096687318927745455464193576840139041 : Int) * 2212843924472807554492084059857080126562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P03LogArgument / pow2z q11EdgeS004G025082P03LogK) = N3.frac (5729434096687318927745455464193576840139041) (4425687848945615108984168119714160253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4425687848945615108984168119714160253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1423412501038 : Int) * 4425687848945615108984168119714160253125000 ≤ (5729434096687318927745455464193576840139041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2825850020184980393794715100424098833852816 rfl
  have hInt18 : (5729434096687318927745455464193576840139041 : Int) * 1099511627776 < ((1423412501038 : Int)+1) * 4425687848945615108984168119714160253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1599837828760634715189453019290061419272183 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082P03LogArgument / pow2z q11EdgeS004G025082P03LogK)) = N3.frac (1423412501038) 1099511627776 := root129_rdn_cert (1423412501038 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P03LogDown = N3.frac (711706250519) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1423412501038 : Int) * 549755813888 = (711706250519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082P03LogArgument / pow2z q11EdgeS004G025082P03LogK)) = q11EdgeS004G025082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P03LogUp_exact : rup (q11EdgeS004G025082P03LogArgument / pow2z q11EdgeS004G025082P03LogK) = q11EdgeS004G025082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P03LogArgument = N3.frac (5729434096687318927745455464193576840139041) (2212843924472807554492084059857080126562500) := rfl
  have hInt10 : (2212843924472807554492084059857080126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4425687848945615108984168119714160253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5729434096687318927745455464193576840139041 : Int) * 1 * (4425687848945615108984168119714160253125000 : Int) = (5729434096687318927745455464193576840139041 : Int) * 2212843924472807554492084059857080126562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P03LogArgument / pow2z q11EdgeS004G025082P03LogK) = N3.frac (5729434096687318927745455464193576840139041) (4425687848945615108984168119714160253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4425687848945615108984168119714160253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1423412501039 : Int)-1) * 4425687848945615108984168119714160253125000 < (5729434096687318927745455464193576840139041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2825850020184980393794715100424098833852815 rfl
  have hInt18 : (5729434096687318927745455464193576840139041 : Int) * 1099511627776 ≤ (1423412501039 : Int) * 4425687848945615108984168119714160253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1599837828760634715189453019290061419272184 rfl
  have hBridge19 : (rup (q11EdgeS004G025082P03LogArgument / pow2z q11EdgeS004G025082P03LogK)) = N3.frac (1423412501039) 1099511627776 := root129_rup_cert (1423412501039 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P03LogUp = N3.frac (1423412501039) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1423412501039 : Int) * 1099511627776 = (1423412501039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082P03LogArgument / pow2z q11EdgeS004G025082P03LogK)) = q11EdgeS004G025082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P03LogY_exact : logCoordinate q11EdgeS004G025082P03LogDown = q11EdgeS004G025082P03LogY := by
  have hBridge1 : q11EdgeS004G025082P03LogDown = N3.frac (711706250519) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((711706250519 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (161950436631 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082P03LogDown - (1 : Rat)) = N3.frac (161950436631) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((711706250519 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1261462064407 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082P03LogDown + (1 : Rat)) = N3.frac (1261462064407) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161950436631 : Int) * 549755813888 * (1261462064407 : Int) = (161950436631 : Int) * 549755813888 * (1261462064407 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082P03LogDown - (1 : Rat)) / (q11EdgeS004G025082P03LogDown + (1 : Rat))) = N3.frac (161950436631) (1261462064407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082P03LogDown = ((q11EdgeS004G025082P03LogDown - (1 : Rat)) / (q11EdgeS004G025082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082P03LogDown = N3.frac (161950436631) (1261462064407) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt23 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161950436631 : Int) * 1261462064407 = (161950436631 : Int) * 1261462064407 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082P03LogDown = q11EdgeS004G025082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082P03LogH0 : Rat := ((3950080428324314052994929566461058149264656628779495963969357556989562341324978186312869227672032232714147683046043038219468 : Rat) / 3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865)
def q11EdgeS004G025082P03LogH1 : Rat := ((2493324409383945444774250758071979146578191354981209888707873241394971608463915319235039748371692769 : Rat) / 7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155)
def q11EdgeS004G025082P03LogH2 : Rat := ((313967458986603314689981962663622461196012866643900146799695489145838884448 : Rat) / 1551336094852203789990199299268777371301096090796635427155745220939865842865)
def q11EdgeS004G025082P03LogH3 : Rat := ((28216012865877521470180410163244052054650608465175 : Rat) / 194978849618457310569236152916725087750383771338477)
def q11EdgeS004G025082P03LogH4 : Rat := ((17740203434642416298549588 : Rat) / 157537367453859051409903251)
def q11EdgeS004G025082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P03LogP1 : Rat := ((26227943924971546630161 : Rat) / 1591286539937970216261649)
def q11EdgeS004G025082P03LogP2 : Rat := ((687905042531451858847771653038105194914885921 : Rat) / 2532192852187757280119950037879546594160828199201)
def q11EdgeS004G025082P03LogP3 : Rat := ((18042334881220086186107109602558559269233909488689279493763292863281 : Rat) / 4029444402213516337636881296802019146236613222848403706898039534908742449)
def q11EdgeS004G025082P03LogP4 : Rat := ((473213347540198590845749939451926168469067048790325330310194504984696273852163596444018241 : Rat) / 6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401)
def q11EdgeS004G025082P03LogP5 : Rat := ((12411413143832400809676035225092424017018256140505519260712364948393301052908635455345038990605181928729564766801 : Rat) / 10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249)
def q11EdgeS004G025082P03LogP6 : Rat := ((325525847966091021505901560297979854780643321400952453850990727132649232078854174127368046661243552877388806705464307988201707358084961 : Rat) / 16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601)
theorem q11EdgeS004G025082P03LogH6_exact : hsum (q11EdgeS004G025082P03LogY ^ 2) 6 0 = q11EdgeS004G025082P03LogH6 := by
  have hBridge1 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt2 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge6 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge8 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082P03LogH5_exact : hsum (q11EdgeS004G025082P03LogY ^ 2) 5 1 = q11EdgeS004G025082P03LogH5 := by
  have hBridge1 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt2 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge6 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge8 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26227943924971546630161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1591286539937970216261649 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH6)) = q11EdgeS004G025082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 5 0 q11EdgeS004G025082P03LogH6 q11EdgeS004G025082P03LogH5 q11EdgeS004G025082P03LogH6_exact hBridge32
theorem q11EdgeS004G025082P03LogH4_exact : hsum (q11EdgeS004G025082P03LogY ^ 2) 4 2 = q11EdgeS004G025082P03LogH4 := by
  have hBridge1 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt2 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge6 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge8 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P03LogH4 = N3.frac (17740203434642416298549588) (157537367453859051409903251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17504151939317672378878139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26227943924971546630161 : Int) * (1 : Int) * (17504151939317672378878139 : Int) = (26227943924971546630161 : Int) * 1591286539937970216261649 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH5) = N3.frac (26227943924971546630161) (17504151939317672378878139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17504151939317672378878139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157537367453859051409903251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17504151939317672378878139 + (26227943924971546630161 : Int) * 9) * (157537367453859051409903251 : Int) = (17740203434642416298549588 : Int) * 9 * 17504151939317672378878139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH5)) = N3.frac (17740203434642416298549588) (157537367453859051409903251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157537367453859051409903251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157537367453859051409903251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17740203434642416298549588 : Int) * 157537367453859051409903251 = (17740203434642416298549588 : Int) * 157537367453859051409903251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH5)) = q11EdgeS004G025082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 4 1 q11EdgeS004G025082P03LogH5 q11EdgeS004G025082P03LogH4 q11EdgeS004G025082P03LogH5_exact hBridge32
theorem q11EdgeS004G025082P03LogH3_exact : hsum (q11EdgeS004G025082P03LogY ^ 2) 3 3 = q11EdgeS004G025082P03LogH3 := by
  have hBridge1 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt2 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge6 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge8 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P03LogH3 = N3.frac (28216012865877521470180410163244052054650608465175) (194978849618457310569236152916725087750383771338477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P03LogH4 = N3.frac (17740203434642416298549588) (157537367453859051409903251) := rfl
  have hInt19 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157537367453859051409903251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27854121374065330081319450416675012535769110191211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26227943924971546630161 : Int) * (17740203434642416298549588 : Int) * (27854121374065330081319450416675012535769110191211 : Int) = (51698784544598769837279963795577074125928324852 : Int) * 1591286539937970216261649 * 157537367453859051409903251 := rfl
  have hBridge23 : ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH4) = N3.frac (51698784544598769837279963795577074125928324852) (27854121374065330081319450416675012535769110191211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27854121374065330081319450416675012535769110191211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (194978849618457310569236152916725087750383771338477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27854121374065330081319450416675012535769110191211 + (51698784544598769837279963795577074125928324852 : Int) * 7) * (194978849618457310569236152916725087750383771338477 : Int) = (28216012865877521470180410163244052054650608465175 : Int) * 7 * 27854121374065330081319450416675012535769110191211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH4)) = N3.frac (28216012865877521470180410163244052054650608465175) (194978849618457310569236152916725087750383771338477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (194978849618457310569236152916725087750383771338477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (194978849618457310569236152916725087750383771338477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28216012865877521470180410163244052054650608465175 : Int) * 194978849618457310569236152916725087750383771338477 = (28216012865877521470180410163244052054650608465175 : Int) * 194978849618457310569236152916725087750383771338477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH4)) = q11EdgeS004G025082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 3 2 q11EdgeS004G025082P03LogH4 q11EdgeS004G025082P03LogH3 q11EdgeS004G025082P03LogH4_exact hBridge32
theorem q11EdgeS004G025082P03LogH2_exact : hsum (q11EdgeS004G025082P03LogY ^ 2) 2 4 = q11EdgeS004G025082P03LogH2 := by
  have hBridge1 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt2 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge6 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge8 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P03LogH2 = N3.frac (313967458986603314689981962663622461196012866643900146799695489145838884448) (1551336094852203789990199299268777371301096090796635427155745220939865842865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P03LogH3 = N3.frac (28216012865877521470180410163244052054650608465175) (194978849618457310569236152916725087750383771338477) := rfl
  have hInt19 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (194978849618457310569236152916725087750383771338477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310267218970440757998039859853755474260219218159327085431149044187973168573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26227943924971546630161 : Int) * (28216012865877521470180410163244052054650608465175 : Int) * (310267218970440757998039859853755474260219218159327085431149044187973168573 : Int) = (740048003232511338388420561973397387158729696914612273709288991573143175 : Int) * 1591286539937970216261649 * 194978849618457310569236152916725087750383771338477 := rfl
  have hBridge23 : ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH3) = N3.frac (740048003232511338388420561973397387158729696914612273709288991573143175) (310267218970440757998039859853755474260219218159327085431149044187973168573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310267218970440757998039859853755474260219218159327085431149044187973168573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1551336094852203789990199299268777371301096090796635427155745220939865842865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 310267218970440757998039859853755474260219218159327085431149044187973168573 + (740048003232511338388420561973397387158729696914612273709288991573143175 : Int) * 5) * (1551336094852203789990199299268777371301096090796635427155745220939865842865 : Int) = (313967458986603314689981962663622461196012866643900146799695489145838884448 : Int) * 5 * 310267218970440757998039859853755474260219218159327085431149044187973168573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH3)) = N3.frac (313967458986603314689981962663622461196012866643900146799695489145838884448) (1551336094852203789990199299268777371301096090796635427155745220939865842865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1551336094852203789990199299268777371301096090796635427155745220939865842865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1551336094852203789990199299268777371301096090796635427155745220939865842865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (313967458986603314689981962663622461196012866643900146799695489145838884448 : Int) * 1551336094852203789990199299268777371301096090796635427155745220939865842865 = (313967458986603314689981962663622461196012866643900146799695489145838884448 : Int) * 1551336094852203789990199299268777371301096090796635427155745220939865842865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH3)) = q11EdgeS004G025082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 2 3 q11EdgeS004G025082P03LogH3 q11EdgeS004G025082P03LogH2 q11EdgeS004G025082P03LogH3_exact hBridge32
theorem q11EdgeS004G025082P03LogH1_exact : hsum (q11EdgeS004G025082P03LogY ^ 2) 1 5 = q11EdgeS004G025082P03LogH1 := by
  have hBridge1 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt2 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge6 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge8 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P03LogH1 = N3.frac (2493324409383945444774250758071979146578191354981209888707873241394971608463915319235039748371692769) (7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P03LogH2 = N3.frac (313967458986603314689981962663622461196012866643900146799695489145838884448) (1551336094852203789990199299268777371301096090796635427155745220939865842865) := rfl
  have hInt19 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1551336094852203789990199299268777371301096090796635427155745220939865842865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2468620246658246137879210701708748118004568534699785373468288661338564917622770963191801066759784385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26227943924971546630161 : Int) * (313967458986603314689981962663622461196012866643900146799695489145838884448 : Int) * (2468620246658246137879210701708748118004568534699785373468288661338564917622770963191801066759784385 : Int) = (8234720908566435631680018787743676191207606760474838413194860018802230280381452014412893870636128 : Int) * 1591286539937970216261649 * 1551336094852203789990199299268777371301096090796635427155745220939865842865 := rfl
  have hBridge23 : ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH2) = N3.frac (8234720908566435631680018787743676191207606760474838413194860018802230280381452014412893870636128) (2468620246658246137879210701708748118004568534699785373468288661338564917622770963191801066759784385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2468620246658246137879210701708748118004568534699785373468288661338564917622770963191801066759784385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2468620246658246137879210701708748118004568534699785373468288661338564917622770963191801066759784385 + (8234720908566435631680018787743676191207606760474838413194860018802230280381452014412893870636128 : Int) * 3) * (7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155 : Int) = (2493324409383945444774250758071979146578191354981209888707873241394971608463915319235039748371692769 : Int) * 3 * 2468620246658246137879210701708748118004568534699785373468288661338564917622770963191801066759784385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH2)) = N3.frac (2493324409383945444774250758071979146578191354981209888707873241394971608463915319235039748371692769) (7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2493324409383945444774250758071979146578191354981209888707873241394971608463915319235039748371692769 : Int) * 7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155 = (2493324409383945444774250758071979146578191354981209888707873241394971608463915319235039748371692769 : Int) * 7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH2)) = q11EdgeS004G025082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 1 4 q11EdgeS004G025082P03LogH2 q11EdgeS004G025082P03LogH1 q11EdgeS004G025082P03LogH2_exact hBridge32
theorem q11EdgeS004G025082P03LogH0_exact : hsum (q11EdgeS004G025082P03LogY ^ 2) 0 6 = q11EdgeS004G025082P03LogH0 := by
  have hBridge1 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt2 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge6 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge8 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P03LogH0 = N3.frac (3950080428324314052994929566461058149264656628779495963969357556989562341324978186312869227672032232714147683046043038219468) (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P03LogH1 = N3.frac (2493324409383945444774250758071979146578191354981209888707873241394971608463915319235039748371692769) (7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155) := rfl
  have hInt19 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26227943924971546630161 : Int) * (2493324409383945444774250758071979146578191354981209888707873241394971608463915319235039748371692769 : Int) * (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 : Int) = (21798257598694973813083141841570483021179536783042219173243532393818738325530027842464855976724898555377231017535053668603 : Int) * 1591286539937970216261649 * 7405860739974738413637632105126244354013705604099356120404865984015694752868312889575403200279353155 := rfl
  have hBridge23 : ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH1) = N3.frac (21798257598694973813083141841570483021179536783042219173243532393818738325530027842464855976724898555377231017535053668603) (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 + (21798257598694973813083141841570483021179536783042219173243532393818738325530027842464855976724898555377231017535053668603 : Int) * 1) * (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 : Int) = (3950080428324314052994929566461058149264656628779495963969357556989562341324978186312869227672032232714147683046043038219468 : Int) * 1 * 3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH1)) = N3.frac (3950080428324314052994929566461058149264656628779495963969357556989562341324978186312869227672032232714147683046043038219468) (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3950080428324314052994929566461058149264656628779495963969357556989562341324978186312869227672032232714147683046043038219468 : Int) * 3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 = (3950080428324314052994929566461058149264656628779495963969357556989562341324978186312869227672032232714147683046043038219468 : Int) * 3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P03LogY ^ 2) * q11EdgeS004G025082P03LogH1)) = q11EdgeS004G025082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 0 5 q11EdgeS004G025082P03LogH1 q11EdgeS004G025082P03LogH0 q11EdgeS004G025082P03LogH1_exact hBridge32
theorem q11EdgeS004G025082P03LogP0_exact : (q11EdgeS004G025082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P03LogP0 := by
  have hBridge1 : q11EdgeS004G025082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082P03LogP1_exact : (q11EdgeS004G025082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P03LogP1 := by
  have hBridge1 : q11EdgeS004G025082P03LogP1 = N3.frac (26227943924971546630161) (1591286539937970216261649) := rfl
  have hBridge2 : q11EdgeS004G025082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt4 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge8 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge10 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26227943924971546630161 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1 * 1591286539937970216261649 := rfl
  have hBridge15 : (q11EdgeS004G025082P03LogP0 * (q11EdgeS004G025082P03LogY ^ 2)) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26227943924971546630161 : Int) * 1591286539937970216261649 = (26227943924971546630161 : Int) * 1591286539937970216261649 := rfl
  have hBridge19 : (q11EdgeS004G025082P03LogP0 * (q11EdgeS004G025082P03LogY ^ 2)) = q11EdgeS004G025082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 0 q11EdgeS004G025082P03LogP0 q11EdgeS004G025082P03LogP1 q11EdgeS004G025082P03LogP0_exact hBridge19
theorem q11EdgeS004G025082P03LogP2_exact : (q11EdgeS004G025082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P03LogP2 := by
  have hBridge1 : q11EdgeS004G025082P03LogP2 = N3.frac (687905042531451858847771653038105194914885921) (2532192852187757280119950037879546594160828199201) := rfl
  have hBridge2 : q11EdgeS004G025082P03LogP1 = N3.frac (26227943924971546630161) (1591286539937970216261649) := rfl
  have hBridge3 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt4 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge8 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge10 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge9.trans hBridge8
  have hInt11 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2532192852187757280119950037879546594160828199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26227943924971546630161 : Int) * (26227943924971546630161 : Int) * (2532192852187757280119950037879546594160828199201 : Int) = (687905042531451858847771653038105194914885921 : Int) * 1591286539937970216261649 * 1591286539937970216261649 := rfl
  have hBridge15 : (q11EdgeS004G025082P03LogP1 * (q11EdgeS004G025082P03LogY ^ 2)) = N3.frac (687905042531451858847771653038105194914885921) (2532192852187757280119950037879546594160828199201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2532192852187757280119950037879546594160828199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2532192852187757280119950037879546594160828199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (687905042531451858847771653038105194914885921 : Int) * 2532192852187757280119950037879546594160828199201 = (687905042531451858847771653038105194914885921 : Int) * 2532192852187757280119950037879546594160828199201 := rfl
  have hBridge19 : (q11EdgeS004G025082P03LogP1 * (q11EdgeS004G025082P03LogY ^ 2)) = q11EdgeS004G025082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 1 q11EdgeS004G025082P03LogP1 q11EdgeS004G025082P03LogP2 q11EdgeS004G025082P03LogP1_exact hBridge19
theorem q11EdgeS004G025082P03LogP3_exact : (q11EdgeS004G025082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P03LogP3 := by
  have hBridge1 : q11EdgeS004G025082P03LogP3 = N3.frac (18042334881220086186107109602558559269233909488689279493763292863281) (4029444402213516337636881296802019146236613222848403706898039534908742449) := rfl
  have hBridge2 : q11EdgeS004G025082P03LogP2 = N3.frac (687905042531451858847771653038105194914885921) (2532192852187757280119950037879546594160828199201) := rfl
  have hBridge3 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt4 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge8 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge10 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge9.trans hBridge8
  have hInt11 : (2532192852187757280119950037879546594160828199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4029444402213516337636881296802019146236613222848403706898039534908742449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (687905042531451858847771653038105194914885921 : Int) * (26227943924971546630161 : Int) * (4029444402213516337636881296802019146236613222848403706898039534908742449 : Int) = (18042334881220086186107109602558559269233909488689279493763292863281 : Int) * 2532192852187757280119950037879546594160828199201 * 1591286539937970216261649 := rfl
  have hBridge15 : (q11EdgeS004G025082P03LogP2 * (q11EdgeS004G025082P03LogY ^ 2)) = N3.frac (18042334881220086186107109602558559269233909488689279493763292863281) (4029444402213516337636881296802019146236613222848403706898039534908742449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4029444402213516337636881296802019146236613222848403706898039534908742449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4029444402213516337636881296802019146236613222848403706898039534908742449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18042334881220086186107109602558559269233909488689279493763292863281 : Int) * 4029444402213516337636881296802019146236613222848403706898039534908742449 = (18042334881220086186107109602558559269233909488689279493763292863281 : Int) * 4029444402213516337636881296802019146236613222848403706898039534908742449 := rfl
  have hBridge19 : (q11EdgeS004G025082P03LogP2 * (q11EdgeS004G025082P03LogY ^ 2)) = q11EdgeS004G025082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 2 q11EdgeS004G025082P03LogP2 q11EdgeS004G025082P03LogP3 q11EdgeS004G025082P03LogP2_exact hBridge19
theorem q11EdgeS004G025082P03LogP4_exact : (q11EdgeS004G025082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P03LogP4 := by
  have hBridge1 : q11EdgeS004G025082P03LogP4 = N3.frac (473213347540198590845749939451926168469067048790325330310194504984696273852163596444018241) (6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401) := rfl
  have hBridge2 : q11EdgeS004G025082P03LogP3 = N3.frac (18042334881220086186107109602558559269233909488689279493763292863281) (4029444402213516337636881296802019146236613222848403706898039534908742449) := rfl
  have hBridge3 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt4 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge8 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge10 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge9.trans hBridge8
  have hInt11 : (4029444402213516337636881296802019146236613222848403706898039534908742449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18042334881220086186107109602558559269233909488689279493763292863281 : Int) * (26227943924971546630161 : Int) * (6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401 : Int) = (473213347540198590845749939451926168469067048790325330310194504984696273852163596444018241 : Int) * 4029444402213516337636881296802019146236613222848403706898039534908742449 * 1591286539937970216261649 := rfl
  have hBridge15 : (q11EdgeS004G025082P03LogP3 * (q11EdgeS004G025082P03LogY ^ 2)) = N3.frac (473213347540198590845749939451926168469067048790325330310194504984696273852163596444018241) (6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (473213347540198590845749939451926168469067048790325330310194504984696273852163596444018241 : Int) * 6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401 = (473213347540198590845749939451926168469067048790325330310194504984696273852163596444018241 : Int) * 6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401 := rfl
  have hBridge19 : (q11EdgeS004G025082P03LogP3 * (q11EdgeS004G025082P03LogY ^ 2)) = q11EdgeS004G025082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 3 q11EdgeS004G025082P03LogP3 q11EdgeS004G025082P03LogP4 q11EdgeS004G025082P03LogP3_exact hBridge19
theorem q11EdgeS004G025082P03LogP5_exact : (q11EdgeS004G025082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P03LogP5 := by
  have hBridge1 : q11EdgeS004G025082P03LogP5 = N3.frac (12411413143832400809676035225092424017018256140505519260712364948393301052908635455345038990605181928729564766801) (10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249) := rfl
  have hBridge2 : q11EdgeS004G025082P03LogP4 = N3.frac (473213347540198590845749939451926168469067048790325330310194504984696273852163596444018241) (6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401) := rfl
  have hBridge3 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt4 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge8 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge10 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge9.trans hBridge8
  have hInt11 : (6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (473213347540198590845749939451926168469067048790325330310194504984696273852163596444018241 : Int) * (26227943924971546630161 : Int) * (10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249 : Int) = (12411413143832400809676035225092424017018256140505519260712364948393301052908635455345038990605181928729564766801 : Int) * 6412000640670769189296651173269475631180697492726715255761788730749519266552651852446236537038401 * 1591286539937970216261649 := rfl
  have hBridge15 : (q11EdgeS004G025082P03LogP4 * (q11EdgeS004G025082P03LogY ^ 2)) = N3.frac (12411413143832400809676035225092424017018256140505519260712364948393301052908635455345038990605181928729564766801) (10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12411413143832400809676035225092424017018256140505519260712364948393301052908635455345038990605181928729564766801 : Int) * 10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249 = (12411413143832400809676035225092424017018256140505519260712364948393301052908635455345038990605181928729564766801 : Int) * 10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249 := rfl
  have hBridge19 : (q11EdgeS004G025082P03LogP4 * (q11EdgeS004G025082P03LogY ^ 2)) = q11EdgeS004G025082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 4 q11EdgeS004G025082P03LogP4 q11EdgeS004G025082P03LogP5 q11EdgeS004G025082P03LogP4_exact hBridge19
theorem q11EdgeS004G025082P03LogP6_exact : (q11EdgeS004G025082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P03LogP6 := by
  have hBridge1 : q11EdgeS004G025082P03LogP6 = N3.frac (325525847966091021505901560297979854780643321400952453850990727132649232078854174127368046661243552877388806705464307988201707358084961) (16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601) := rfl
  have hBridge2 : q11EdgeS004G025082P03LogP5 = N3.frac (12411413143832400809676035225092424017018256140505519260712364948393301052908635455345038990605181928729564766801) (10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249) := rfl
  have hBridge3 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hInt4 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge8 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge10 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge9.trans hBridge8
  have hInt11 : (10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12411413143832400809676035225092424017018256140505519260712364948393301052908635455345038990605181928729564766801 : Int) * (26227943924971546630161 : Int) * (16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601 : Int) = (325525847966091021505901560297979854780643321400952453850990727132649232078854174127368046661243552877388806705464307988201707358084961 : Int) * 10203330313573036569303497206803864068164875563627152583886010453495437929868696515507543822585213854957845329944176583249 * 1591286539937970216261649 := rfl
  have hBridge15 : (q11EdgeS004G025082P03LogP5 * (q11EdgeS004G025082P03LogY ^ 2)) = N3.frac (325525847966091021505901560297979854780643321400952453850990727132649232078854174127368046661243552877388806705464307988201707358084961) (16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325525847966091021505901560297979854780643321400952453850990727132649232078854174127368046661243552877388806705464307988201707358084961 : Int) * 16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601 = (325525847966091021505901560297979854780643321400952453850990727132649232078854174127368046661243552877388806705464307988201707358084961 : Int) * 16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601 := rfl
  have hBridge19 : (q11EdgeS004G025082P03LogP5 * (q11EdgeS004G025082P03LogY ^ 2)) = q11EdgeS004G025082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03LogY ^ 2) 5 q11EdgeS004G025082P03LogP5 q11EdgeS004G025082P03LogP6 q11EdgeS004G025082P03LogP5_exact hBridge19
def q11EdgeS004G025082P03LogPositive : QI := ⟨((1046007448525 : Rat) / 1099511627776), ((523003724269 : Rat) / 549755813888)⟩
theorem q11EdgeS004G025082P03LogPositive_exact : logPos q11EdgeS004G025082P03LogArgument q11EdgeS004G025082P03LogK = q11EdgeS004G025082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082P03LogArgument q11EdgeS004G025082P03LogK q11EdgeS004G025082P03LogDown q11EdgeS004G025082P03LogUp q11EdgeS004G025082P03LogY q11EdgeS004G025082P03LogH0 q11EdgeS004G025082P03LogP6 q11EdgeS004G025082P03LogPositive
    q11EdgeS004G025082P03LogDown_exact q11EdgeS004G025082P03LogUp_exact q11EdgeS004G025082P03LogY_exact q11EdgeS004G025082P03LogH0_exact q11EdgeS004G025082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P03LogDown = N3.frac (711706250519) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082P03LogUp = N3.frac (1423412501039) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082P03LogY = N3.frac (161950436631) (1261462064407) := rfl
  have hBridge7 : q11EdgeS004G025082P03LogH0 = N3.frac (3950080428324314052994929566461058149264656628779495963969357556989562341324978186312869227672032232714147683046043038219468) (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865) := rfl
  have hBridge8 : q11EdgeS004G025082P03LogP6 = N3.frac (325525847966091021505901560297979854780643321400952453850990727132649232078854174127368046661243552877388806705464307988201707358084961) (16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (711706250519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711706250518 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1261462064407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261462064406 rfl
  have hInt15 : (0 : Int) * 1261462064407 ≤ (161950436631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161950436631 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G025082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161950436631 : Int) * (3950080428324314052994929566461058149264656628779495963969357556989562341324978186312869227672032232714147683046043038219468 : Int) * (4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055 : Int) = (639717250094690160556098116517459900731691912607127851984939700259019087087174872339919639395889367755162019480323666116460663404532308 : Int) * 1261462064407 * 3928282170725619079181846424619487666243477091996453744796114024595743602999448158470404371695307334158770452028507984550865 := rfl
  have hBridge21 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogH0) = N3.frac (639717250094690160556098116517459900731691912607127851984939700259019087087174872339919639395889367755162019480323666116460663404532308) (4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (639717250094690160556098116517459900731691912607127851984939700259019087087174872339919639395889367755162019480323666116460663404532308 : Int) * (4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055 : Int) = (1279434500189380321112196233034919801463383825214255703969879400518038174174349744679839278791778735510324038960647332232921326809064616 : Int) * 1 * 4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogH0)) = N3.frac (1279434500189380321112196233034919801463383825214255703969879400518038174174349744679839278791778735510324038960647332232921326809064616) (4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20481630655049399608391016101344395800449586614734946978064703688238834722710350605926888437451154193254962403402767201837096844542653821954286862161897127607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161950436631 : Int) * (325525847966091021505901560297979854780643321400952453850990727132649232078854174127368046661243552877388806705464307988201707358084961 : Int) * (20481630655049399608391016101344395800449586614734946978064703688238834722710350605926888437451154193254962403402767201837096844542653821954286862161897127607 : Int) = (52719053212784964215169568833562011948967158627958316520438825671064721790937285322104158563625975133926853653102005292275527703141544901944606391 : Int) * 1261462064407 * 16236422190529842026898535726712659794799452707324197207236630323980576066574647421843521199033727791316469737560783293321342435677770370614517601 := rfl
  have hBridge31 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) = N3.frac (52719053212784964215169568833562011948967158627958316520438825671064721790937285322104158563625975133926853653102005292275527703141544901944606391) (20481630655049399608391016101344395800449586614734946978064703688238834722710350605926888437451154193254962403402767201837096844542653821954286862161897127607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1261462064407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (161950436631 : Int) * (161950436631 : Int) * (1591286539937970216261649 : Int) = (26227943924971546630161 : Int) * 1261462064407 * 1261462064407 := rfl
  have hBridge36 : (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) = N3.frac (26227943924971546630161) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G025082P03LogY ^ 2) = (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogY) := pow_two q11EdgeS004G025082P03LogY
  have hBridge38 : (q11EdgeS004G025082P03LogY ^ 2) = N3.frac (26227943924971546630161) (1591286539937970216261649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1591286539937970216261649 - (26227943924971546630161 : Int) * 1) * (1591286539937970216261649 : Int) = (1565058596012998669631488 : Int) * 1 * 1591286539937970216261649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2)) = N3.frac (1565058596012998669631488) (1591286539937970216261649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (20481630655049399608391016101344395800449586614734946978064703688238834722710350605926888437451154193254962403402767201837096844542653821954286862161897127607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1591286539937970216261649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20144047795627014189743782822994419806265426897780818532970220544128484990115769595586423135440105165608576223558564344244398151122679752997600199014176784384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1565058596012998669631488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (52719053212784964215169568833562011948967158627958316520438825671064721790937285322104158563625975133926853653102005292275527703141544901944606391 : Int) * 1591286539937970216261649 * (20144047795627014189743782822994419806265426897780818532970220544128484990115769595586423135440105165608576223558564344244398151122679752997600199014176784384 : Int) = (52719053212784964215169568833562011948967158627958316520438825671064721790937285322104158563625975133926853653102005292275527703141544901944606391 : Int) * 20481630655049399608391016101344395800449586614734946978064703688238834722710350605926888437451154193254962403402767201837096844542653821954286862161897127607 * (1565058596012998669631488 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) / ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2))) = N3.frac (52719053212784964215169568833562011948967158627958316520438825671064721790937285322104158563625975133926853653102005292275527703141544901944606391) (20144047795627014189743782822994419806265426897780818532970220544128484990115769595586423135440105165608576223558564344244398151122679752997600199014176784384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (20144047795627014189743782822994419806265426897780818532970220544128484990115769595586423135440105165608576223558564344244398151122679752997600199014176784384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10072023897813507094871891411497209903132713448890409266485110272064242495057884797793211567720052582804288111779282172122199075561339876498800099507088392192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (52719053212784964215169568833562011948967158627958316520438825671064721790937285322104158563625975133926853653102005292275527703141544901944606391 : Int) * (10072023897813507094871891411497209903132713448890409266485110272064242495057884797793211567720052582804288111779282172122199075561339876498800099507088392192 : Int) = (52719053212784964215169568833562011948967158627958316520438825671064721790937285322104158563625975133926853653102005292275527703141544901944606391 : Int) * 1 * 20144047795627014189743782822994419806265426897780818532970220544128484990115769595586423135440105165608576223558564344244398151122679752997600199014176784384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) / ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2)))) = N3.frac (52719053212784964215169568833562011948967158627958316520438825671064721790937285322104158563625975133926853653102005292275527703141544901944606391) (10072023897813507094871891411497209903132713448890409266485110272064242495057884797793211567720052582804288111779282172122199075561339876498800099507088392192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G025082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G025082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G025082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G025082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1423412501039 : Int) * 549755813888 - (711706250519 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G025082P03LogUp - q11EdgeS004G025082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1423412501038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (711706250519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1423412501038 : Int) = (1 : Int) * 1099511627776 * (711706250519 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G025082P03LogUp - q11EdgeS004G025082P03LogDown) / q11EdgeS004G025082P03LogDown) = N3.frac (1) (1423412501038) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10072023897813507094871891411497209903132713448890409266485110272064242495057884797793211567720052582804288111779282172122199075561339876498800099507088392192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1279434500189380321112196233034919801463383825214255703969879400518038174174349744679839278791778735510324038960647332232921326809064616 : Int) * 10072023897813507094871891411497209903132713448890409266485110272064242495057884797793211567720052582804288111779282172122199075561339876498800099507088392192 - (52719053212784964215169568833562011948967158627958316520438825671064721790937285322104158563625975133926853653102005292275527703141544901944606391 : Int) * 4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055) * (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 : Int) = (91017725568926844312687649921331017561991174929352336211226657551705043457580683839652619664901505244229385511703470641720405365991350428461592108750061513979 : Int) * 4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055 * 10072023897813507094871891411497209903132713448890409266485110272064242495057884797793211567720052582804288111779282172122199075561339876498800099507088392192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) / ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2))))) = N3.frac (91017725568926844312687649921331017561991174929352336211226657551705043457580683839652619664901505244229385511703470641720405365991350428461592108750061513979) (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G025082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((91017725568926844312687649921331017561991174929352336211226657551705043457580683839652619664901505244229385511703470641720405365991350428461592108750061513979 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720) * (33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000 : Int) = (31983046476792397922991207254545469255770511593288709275861574370457615612371223194501647690353897905296076835369602923723303448448054286435518311984045307464704858100428299 : Int) * 352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) / ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2))))) + ((q11EdgeS004G025082P03LogK : Rat) * L2.lo)) = N3.frac (31983046476792397922991207254545469255770511593288709275861574370457615612371223194501647690353897905296076835369602923723303448448054286435518311984045307464704858100428299) (33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10072023897813507094871891411497209903132713448890409266485110272064242495057884797793211567720052582804288111779282172122199075561339876498800099507088392192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1279434500189380321112196233034919801463383825214255703969879400518038174174349744679839278791778735510324038960647332232921326809064616 : Int) * 10072023897813507094871891411497209903132713448890409266485110272064242495057884797793211567720052582804288111779282172122199075561339876498800099507088392192 + (52719053212784964215169568833562011948967158627958316520438825671064721790937285322104158563625975133926853653102005292275527703141544901944606391 : Int) * 4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055) * (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 : Int) = (91017725572617178037582597416392887380340515765780037315183739708135761254555214365018229637448796343683203771078350397437545736450637367681500251886183961349 : Int) * 4955378936656750664787838387358530820902171219167659598033591930777911899064948111265850782130840148142250363120714243007617025597562055 * 10072023897813507094871891411497209903132713448890409266485110272064242495057884797793211567720052582804288111779282172122199075561339876498800099507088392192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) / ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2))))) = N3.frac (91017725572617178037582597416392887380340515765780037315183739708135761254555214365018229637448796343683203771078350397437545736450637367681500251886183961349) (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1423412501038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((91017725572617178037582597416392887380340515765780037315183739708135761254555214365018229637448796343683203771078350397437545736450637367681500251886183961349 : Int) * 1423412501038 + (1 : Int) * 352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720) * (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 : Int) = (91017725572864836981259432321793789485384742904135037851640089337976224186943294393476739660638018723562394806764456701035481354473957941398845111622103126789 : Int) * 352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 * 1423412501038 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) / ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2))))) + ((q11EdgeS004G025082P03LogUp - q11EdgeS004G025082P03LogDown) / q11EdgeS004G025082P03LogDown)) = N3.frac (91017725572864836981259432321793789485384742904135037851640089337976224186943294393476739660638018723562394806764456701035481354473957941398845111622103126789) (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G025082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((91017725572864836981259432321793789485384742904135037851640089337976224186943294393476739660638018723562394806764456701035481354473957941398845111622103126789 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720) * (33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000 : Int) = (31983046477167954169646128141241926610479572660315334335659154780173491719938971208317181183688051981610599740712771935765656703948359690045893713530207770508628999362744821 : Int) * 352520836423472748320516199402402346609644970711164324326978859522248487327025967922762404870201840398150083912274876024276967644646895677458003482748093726720 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) / ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2))))) + ((q11EdgeS004G025082P03LogUp - q11EdgeS004G025082P03LogDown) / q11EdgeS004G025082P03LogDown)) + ((q11EdgeS004G025082P03LogK : Rat) * L2.hi)) = N3.frac (31983046477167954169646128141241926610479572660315334335659154780173491719938971208317181183688051981610599740712771935765656703948359690045893713530207770508628999362744821) (33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1046007448525 : Int) * 33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000 ≤ (31983046476792397922991207254545469255770511593288709275861574370457615612371223194501647690353897905296076835369602923723303448448054286435518311984045307464704858100428299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12060125149876443155734457489144497280908158090970869967879763967415260249776298368492989999986499468052207038971881699805021284092378612927540843103242197417018316264833024 rfl
  have hInt114 : (31983046476792397922991207254545469255770511593288709275861574370457615612371223194501647690353897905296076835369602923723303448448054286435518311984045307464704858100428299 : Int) * 1099511627776 < ((1046007448525 : Int)+1) * 33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21558881619635041783889966434577039985789245884626924023874659128502297211678662256465277676386204122164437621241100098774859205700149127308551102807029802582981683735166975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) / ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2))))) + ((q11EdgeS004G025082P03LogK : Rat) * L2.lo))) = N3.frac (1046007448525) 1099511627776 := root129_rdn_cert (1046007448525 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1046007448538 : Int)-1) * 33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000 < (31983046477167954169646128141241926610479572660315334335659154780173491719938971208317181183688051981610599740712771935765656703948359690045893713530207770508628999362744821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21560503996735642972364459693212802783571270213468315419778631518166061581224938718677171828080862988156999429385674325600074995354570766545154439754454543409624829023748095 rfl
  have hInt118 : (31983046477167954169646128141241926610479572660315334335659154780173491719938971208317181183688051981610599740712771935765656703948359690045893713530207770508628999362744821 : Int) * 1099511627776 ≤ (1046007448538 : Int) * 33619006769511484939624423923721537266697403975597793991754423095917557461454960624958267676372703590216644660212981798579880489792527740236091945910272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12058502772775841967259964230508734483126133762129478571975791577751495880230021906281095848291840602059645230827307472979805494437956973690937506155817456590375170976251904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) / ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2))))) + ((q11EdgeS004G025082P03LogUp - q11EdgeS004G025082P03LogDown) / q11EdgeS004G025082P03LogDown)) + ((q11EdgeS004G025082P03LogK : Rat) * L2.hi))) = N3.frac (1046007448538) 1099511627776 := root129_rup_cert (1046007448538 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G025082P03LogPositive.lo = N3.frac (1046007448525) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G025082P03LogPositive.hi = N3.frac (523003724269) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1046007448525 : Int) * 1099511627776 = (1046007448525 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) / ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2))))) + ((q11EdgeS004G025082P03LogK : Rat) * L2.lo))) = q11EdgeS004G025082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1046007448538 : Int) * 549755813888 = (523003724269 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P03LogY * q11EdgeS004G025082P03LogP6) / ((1 : Rat) - (q11EdgeS004G025082P03LogY ^ 2))))) + ((q11EdgeS004G025082P03LogUp - q11EdgeS004G025082P03LogDown) / q11EdgeS004G025082P03LogDown)) + ((q11EdgeS004G025082P03LogK : Rat) * L2.hi))) = q11EdgeS004G025082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G025082P03LogValue : QI := ⟨((1046007448525 : Rat) / 1099511627776), ((523003724269 : Rat) / 549755813888)⟩
theorem q11EdgeS004G025082P03LogValue_exact : logI q11EdgeS004G025082P03LogArgument = q11EdgeS004G025082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082P03LogArgument q11EdgeS004G025082P03LogK q11EdgeS004G025082P03LogPositive q11EdgeS004G025082P03LogValue q11EdgeS004G025082P03LogK_exact q11EdgeS004G025082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P03LogArgument = N3.frac (5729434096687318927745455464193576840139041) (2212843924472807554492084059857080126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2212843924472807554492084059857080126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2212843924472807554492084059857080126562499 rfl
  have hInt7 : (0 : Int) * 2212843924472807554492084059857080126562500 < (5729434096687318927745455464193576840139041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5729434096687318927745455464193576840139040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P03LogPositive.lo = N3.frac (1046007448525) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G025082P03LogPositive.hi = N3.frac (523003724269) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G025082P03LogValue.lo = N3.frac (1046007448525) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G025082P03LogValue.hi = N3.frac (523003724269) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1046007448525 : Int) * 1099511627776 = (1046007448525 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G025082P03LogPositive.lo = q11EdgeS004G025082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (523003724269 : Int) * 549755813888 = (523003724269 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G025082P03LogPositive.hi = q11EdgeS004G025082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082P03AtanMagnitude : Rat := ((2042591098431433177071 : Rat) / 1247900517387500000000)
def q11EdgeS004G025082P03AtanReduced : Rat := ((1247900517387500000000 : Rat) / 2042591098431433177071)
def q11EdgeS004G025082P03AtanRatio : Rat := ((453209936343566822929 : Rat) / 5333082714250366354142)
def q11EdgeS004G025082P03AtanDown : Rat := ((93437439757 : Rat) / 1099511627776)
def q11EdgeS004G025082P03AtanUp : Rat := ((46718719879 : Rat) / 549755813888)
def q11EdgeS004G025082P03AtanIndex : Nat := 2
theorem q11EdgeS004G025082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082P03AtanArgument = q11EdgeS004G025082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082P03AtanArgument = N3.frac (2042591098431433177071) (1247900517387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247900517387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247900517387499999999 rfl
  have hInt5 : (0 : Int) * 1247900517387500000000 ≤ (2042591098431433177071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2042591098431433177071 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082P03AtanMagnitude = N3.frac (2042591098431433177071) (1247900517387500000000) := rfl
  have hInt8 : (1247900517387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1247900517387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2042591098431433177071 : Int) * 1247900517387500000000 = (2042591098431433177071 : Int) * 1247900517387500000000 := rfl
  have hBridge11 : q11EdgeS004G025082P03AtanArgument = q11EdgeS004G025082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082P03AtanMagnitude = q11EdgeS004G025082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G025082P03AtanMagnitude = N3.frac (2042591098431433177071) (1247900517387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1247900517387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247900517387499999999 rfl
  have hInt5 : (1 : Int) * 1247900517387500000000 < (2042591098431433177071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794690581043933177070 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1247900517387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2042591098431433177071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2042591098431433177071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1247900517387500000000 * (2042591098431433177071 : Int) = (1247900517387500000000 : Int) * 1 * (2042591098431433177071 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082P03AtanMagnitude) = N3.frac (1247900517387500000000) (2042591098431433177071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082P03AtanReduced = N3.frac (1247900517387500000000) (2042591098431433177071) := rfl
  have hInt14 : (2042591098431433177071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2042591098431433177071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1247900517387500000000 : Int) * 2042591098431433177071 = (1247900517387500000000 : Int) * 2042591098431433177071 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082P03AtanMagnitude) = q11EdgeS004G025082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082P03AtanIndex_exact : atIdx q11EdgeS004G025082P03AtanReduced = q11EdgeS004G025082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G025082P03AtanReduced = N3.frac (1247900517387500000000) (2042591098431433177071) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2042591098431433177071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2042591098431433177070 rfl
  have hInt12 : (1 : Int) * 2042591098431433177071 ≤ (1247900517387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7940613040668566822929 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2042591098431433177071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2042591098431433177070 rfl
  have hInt24 : (3 : Int) * 2042591098431433177071 ≤ (1247900517387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3855430843805700468787 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2042591098431433177071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2042591098431433177070 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1247900517387500000000 : Int) * 8 < (5 : Int) * 2042591098431433177071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229751353057165885354 rfl
  have hBridge37 : q11EdgeS004G025082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G025082P03AtanIndex]
theorem q11EdgeS004G025082P03AtanRatio_exact : (q11EdgeS004G025082P03AtanReduced - (q11EdgeS004G025082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082P03AtanReduced * ((q11EdgeS004G025082P03AtanIndex : Rat) / 4)) = q11EdgeS004G025082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G025082P03AtanReduced = N3.frac (1247900517387500000000) (2042591098431433177071) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G025082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G025082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G025082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2042591098431433177071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4085182196862866354142 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1247900517387500000000 : Int) * 2 - (1 : Int) * 2042591098431433177071) * (4085182196862866354142 : Int) = (453209936343566822929 : Int) * 2042591098431433177071 * 2 := rfl
  have hBridge16 : (q11EdgeS004G025082P03AtanReduced - ((q11EdgeS004G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (453209936343566822929) (4085182196862866354142) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2042591098431433177071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2042591098431433177071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1247900517387500000000 : Int) * (1 : Int) * (2042591098431433177071 : Int) = (623950258693750000000 : Int) * 2042591098431433177071 * 2 := rfl
  have hBridge22 : (q11EdgeS004G025082P03AtanReduced * ((q11EdgeS004G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (623950258693750000000) (2042591098431433177071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2042591098431433177071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2042591098431433177071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2042591098431433177071 + (623950258693750000000 : Int) * 1) * (2042591098431433177071 : Int) = (2666541357125183177071 : Int) * 1 * 2042591098431433177071 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082P03AtanReduced * ((q11EdgeS004G025082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2666541357125183177071) (2042591098431433177071) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4085182196862866354142 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2042591098431433177071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5333082714250366354142 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2666541357125183177071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (453209936343566822929 : Int) * 2042591098431433177071 * (5333082714250366354142 : Int) = (453209936343566822929 : Int) * 4085182196862866354142 * (2666541357125183177071 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P03AtanReduced - ((q11EdgeS004G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P03AtanReduced * ((q11EdgeS004G025082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (453209936343566822929) (5333082714250366354142) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082P03AtanRatio = N3.frac (453209936343566822929) (5333082714250366354142) := rfl
  have hInt35 : (5333082714250366354142 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5333082714250366354142 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (453209936343566822929 : Int) * 5333082714250366354142 = (453209936343566822929 : Int) * 5333082714250366354142 := rfl
  have hBridge38 : ((q11EdgeS004G025082P03AtanReduced - ((q11EdgeS004G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P03AtanReduced * ((q11EdgeS004G025082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082P03AtanDown_exact : rdn q11EdgeS004G025082P03AtanRatio = q11EdgeS004G025082P03AtanDown := by
  have hBridge1 : q11EdgeS004G025082P03AtanRatio = N3.frac (453209936343566822929) (5333082714250366354142) := rfl
  have hInt2 : 0 < (5333082714250366354142 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (93437439757 : Int) * 5333082714250366354142 ≤ (453209936343566822929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1505847434170697652410 rfl
  have hInt4 : (453209936343566822929 : Int) * 1099511627776 < ((93437439757 : Int)+1) * 5333082714250366354142 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3827235280079668701731 rfl
  have hBridge5 : (rdn q11EdgeS004G025082P03AtanRatio) = N3.frac (93437439757) 1099511627776 := root129_rdn_cert (93437439757 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93437439757 : Int) * 1099511627776 = (93437439757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082P03AtanRatio) = q11EdgeS004G025082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082P03AtanUp_exact : rup q11EdgeS004G025082P03AtanRatio = q11EdgeS004G025082P03AtanUp := by
  have hBridge1 : q11EdgeS004G025082P03AtanRatio = N3.frac (453209936343566822929) (5333082714250366354142) := rfl
  have hInt2 : 0 < (5333082714250366354142 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((93437439758 : Int)-1) * 5333082714250366354142 < (453209936343566822929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1505847434170697652409 rfl
  have hInt4 : (453209936343566822929 : Int) * 1099511627776 ≤ (93437439758 : Int) * 5333082714250366354142 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827235280079668701732 rfl
  have hBridge5 : (rup q11EdgeS004G025082P03AtanRatio) = N3.frac (93437439758) 1099511627776 := root129_rup_cert (93437439758 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P03AtanUp = N3.frac (46718719879) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93437439758 : Int) * 549755813888 = (46718719879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082P03AtanRatio) = q11EdgeS004G025082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082P03AtanH0 : Rat := ((8926049830414269543048997774139194962316955585756729422663213992922570057521102160154168355078177581983520157850342504175533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G025082P03AtanH1 : Rat := ((2456429951185751821758850982070774786057881229042768047668400861553346266591934587975384008809586843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G025082P03AtanH2 : Rat := ((1218144221323403843651547163493132141079734849209371934986045985361874949213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G025082P03AtanH3 : Rat := ((143880760416673980108361303252713964590258292721839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G025082P03AtanH4 : Rat := ((13219609019425833883796495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G025082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P03AtanP1 : Rat := ((8730555148343004219049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G025082P03AtanP2 : Rat := ((76222593198258536404925585122789414374464401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G025082P03AtanP3 : Rat := ((665465553467110520698826768257050570148887131743283564712656574649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G025082P03AtanP4 : Rat := ((5809883713867208497643099397625668667886247808214297762605925555623094865525615616288801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G025082P03AtanP5 : Rat := ((50723510169377530763527832935040208431363057886673804593547478386248564716253362209597439682667647030649570249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G025082P03AtanP6 : Rat := ((442844402851287731156117642126291078335488557929935856279949113696296520779475346432605202811057011007507817972160931462445709473201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G025082P03AtanH6_exact : hsum (-q11EdgeS004G025082P03AtanDown ^ 2) 6 0 = q11EdgeS004G025082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge8 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (-8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082P03AtanH5_exact : hsum (-q11EdgeS004G025082P03AtanDown ^ 2) 5 1 = q11EdgeS004G025082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge8 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (-8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8730555148343004219049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH6)) = q11EdgeS004G025082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P03AtanDown ^ 2) 5 0 q11EdgeS004G025082P03AtanH6 q11EdgeS004G025082P03AtanH5 q11EdgeS004G025082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7009a6260e718016 : q11EdgeS004G025082P03AtanH4 = N3.frac (13219609019425833883796495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanH4_exact : hsum (-q11EdgeS004G025082P03AtanDown ^ 2) 4 2 = q11EdgeS004G025082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge8 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (-8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P03AtanH4 = N3.frac (13219609019425833883796495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7009a6260e718016
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8730555148343004219049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8730555148343004219049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH5) = N3.frac (-8730555148343004219049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8730555148343004219049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13219609019425833883796495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH5)) = N3.frac (13219609019425833883796495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13219609019425833883796495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13219609019425833883796495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH5)) = q11EdgeS004G025082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P03AtanDown ^ 2) 4 1 q11EdgeS004G025082P03AtanH5 q11EdgeS004G025082P03AtanH4 q11EdgeS004G025082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1010a288dd2e5955 : q11EdgeS004G025082P03AtanH3 = N3.frac (143880760416673980108361303252713964590258292721839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanH3_exact : hsum (-q11EdgeS004G025082P03AtanDown ^ 2) 3 3 = q11EdgeS004G025082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge8 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (-8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P03AtanH3 = N3.frac (143880760416673980108361303252713964590258292721839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1010a288dd2e5955
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P03AtanH4 = N3.frac (13219609019425833883796495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7009a6260e718016
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8730555148343004219049 : Int) * (13219609019425833883796495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-115414525583629827686213598028293479382718433255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH4) = N3.frac (-115414525583629827686213598028293479382718433255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-115414525583629827686213598028293479382718433255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143880760416673980108361303252713964590258292721839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH4)) = N3.frac (143880760416673980108361303252713964590258292721839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143880760416673980108361303252713964590258292721839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143880760416673980108361303252713964590258292721839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH4)) = q11EdgeS004G025082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P03AtanDown ^ 2) 3 2 q11EdgeS004G025082P03AtanH4 q11EdgeS004G025082P03AtanH3 q11EdgeS004G025082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1c0a625326884b95 : q11EdgeS004G025082P03AtanH2 = N3.frac (1218144221323403843651547163493132141079734849209371934986045985361874949213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanH2_exact : hsum (-q11EdgeS004G025082P03AtanDown ^ 2) 2 4 = q11EdgeS004G025082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge8 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (-8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P03AtanH2 = N3.frac (1218144221323403843651547163493132141079734849209371934986045985361874949213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c0a625326884b95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P03AtanH3 = N3.frac (143880760416673980108361303252713964590258292721839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1010a288dd2e5955
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8730555148343004219049 : Int) * (143880760416673980108361303252713964590258292721839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1256158913603299349935600904342078077742298265086400598445422426782111111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH3) = N3.frac (-1256158913603299349935600904342078077742298265086400598445422426782111111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1256158913603299349935600904342078077742298265086400598445422426782111111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218144221323403843651547163493132141079734849209371934986045985361874949213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH3)) = N3.frac (1218144221323403843651547163493132141079734849209371934986045985361874949213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218144221323403843651547163493132141079734849209371934986045985361874949213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218144221323403843651547163493132141079734849209371934986045985361874949213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH3)) = q11EdgeS004G025082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P03AtanDown ^ 2) 2 3 q11EdgeS004G025082P03AtanH3 q11EdgeS004G025082P03AtanH2 q11EdgeS004G025082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3603d665f029928b : q11EdgeS004G025082P03AtanH1 = N3.frac (2456429951185751821758850982070774786057881229042768047668400861553346266591934587975384008809586843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanH1_exact : hsum (-q11EdgeS004G025082P03AtanDown ^ 2) 1 5 = q11EdgeS004G025082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge8 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (-8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P03AtanH1 = N3.frac (2456429951185751821758850982070774786057881229042768047668400861553346266591934587975384008809586843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3603d665f029928b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P03AtanH2 = N3.frac (1218144221323403843651547163493132141079734849209371934986045985361874949213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c0a625326884b95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8730555148343004219049 : Int) * (1218144221323403843651547163493132141079734849209371934986045985361874949213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10635075302899323407399088555057906308242494279165901620432195481317516684705247301137201602158437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH2) = N3.frac (-10635075302899323407399088555057906308242494279165901620432195481317516684705247301137201602158437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10635075302899323407399088555057906308242494279165901620432195481317516684705247301137201602158437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456429951185751821758850982070774786057881229042768047668400861553346266591934587975384008809586843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH2)) = N3.frac (2456429951185751821758850982070774786057881229042768047668400861553346266591934587975384008809586843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456429951185751821758850982070774786057881229042768047668400861553346266591934587975384008809586843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456429951185751821758850982070774786057881229042768047668400861553346266591934587975384008809586843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH2)) = q11EdgeS004G025082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P03AtanDown ^ 2) 1 4 q11EdgeS004G025082P03AtanH2 q11EdgeS004G025082P03AtanH1 q11EdgeS004G025082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_99982d175ecba40f : q11EdgeS004G025082P03AtanH0 = N3.frac (8926049830414269543048997774139194962316955585756729422663213992922570057521102160154168355078177581983520157850342504175533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanH0_exact : hsum (-q11EdgeS004G025082P03AtanDown ^ 2) 0 6 = q11EdgeS004G025082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge8 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (-8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P03AtanH0 = N3.frac (8926049830414269543048997774139194962316955585756729422663213992922570057521102160154168355078177581983520157850342504175533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99982d175ecba40f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P03AtanH1 = N3.frac (2456429951185751821758850982070774786057881229042768047668400861553346266591934587975384008809586843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3603d665f029928b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8730555148343004219049 : Int) * (2456429951185751821758850982070774786057881229042768047668400861553346266591934587975384008809586843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21445997156868720108762156851241182235474986396530049295020677490773952767252579237552794037500003941884333035227560372307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH1) = N3.frac (-21445997156868720108762156851241182235474986396530049295020677490773952767252579237552794037500003941884333035227560372307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21445997156868720108762156851241182235474986396530049295020677490773952767252579237552794037500003941884333035227560372307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926049830414269543048997774139194962316955585756729422663213992922570057521102160154168355078177581983520157850342504175533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH1)) = N3.frac (8926049830414269543048997774139194962316955585756729422663213992922570057521102160154168355078177581983520157850342504175533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926049830414269543048997774139194962316955585756729422663213992922570057521102160154168355078177581983520157850342504175533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926049830414269543048997774139194962316955585756729422663213992922570057521102160154168355078177581983520157850342504175533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P03AtanDown ^ 2)) * q11EdgeS004G025082P03AtanH1)) = q11EdgeS004G025082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P03AtanDown ^ 2) 0 5 q11EdgeS004G025082P03AtanH1 q11EdgeS004G025082P03AtanH0 q11EdgeS004G025082P03AtanH1_exact hBridge33
theorem q11EdgeS004G025082P03AtanP0_exact : (q11EdgeS004G025082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G025082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_354085754471cf73 : q11EdgeS004G025082P03AtanP1 = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanP1_exact : (q11EdgeS004G025082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G025082P03AtanP1 = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_354085754471cf73
  have hBridge2 : q11EdgeS004G025082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge10 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8730555148343004219049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P03AtanP0 * (q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8730555148343004219049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8730555148343004219049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P03AtanP0 * (q11EdgeS004G025082P03AtanDown ^ 2)) = q11EdgeS004G025082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03AtanDown ^ 2) 0 q11EdgeS004G025082P03AtanP0 q11EdgeS004G025082P03AtanP1 q11EdgeS004G025082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_48c733a5aeeab350 : q11EdgeS004G025082P03AtanP2 = N3.frac (76222593198258536404925585122789414374464401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanP2_exact : (q11EdgeS004G025082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G025082P03AtanP2 = N3.frac (76222593198258536404925585122789414374464401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48c733a5aeeab350
  have hBridge2 : q11EdgeS004G025082P03AtanP1 = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_354085754471cf73
  have hBridge3 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge10 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8730555148343004219049 : Int) * (8730555148343004219049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (76222593198258536404925585122789414374464401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P03AtanP1 * (q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (76222593198258536404925585122789414374464401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76222593198258536404925585122789414374464401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (76222593198258536404925585122789414374464401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P03AtanP1 * (q11EdgeS004G025082P03AtanDown ^ 2)) = q11EdgeS004G025082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03AtanDown ^ 2) 1 q11EdgeS004G025082P03AtanP1 q11EdgeS004G025082P03AtanP2 q11EdgeS004G025082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8c0289bdd6c88f30 : q11EdgeS004G025082P03AtanP3 = N3.frac (665465553467110520698826768257050570148887131743283564712656574649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanP3_exact : (q11EdgeS004G025082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G025082P03AtanP3 = N3.frac (665465553467110520698826768257050570148887131743283564712656574649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c0289bdd6c88f30
  have hBridge2 : q11EdgeS004G025082P03AtanP2 = N3.frac (76222593198258536404925585122789414374464401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48c733a5aeeab350
  have hBridge3 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge10 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76222593198258536404925585122789414374464401 : Int) * (8730555148343004219049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (665465553467110520698826768257050570148887131743283564712656574649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P03AtanP2 * (q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (665465553467110520698826768257050570148887131743283564712656574649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (665465553467110520698826768257050570148887131743283564712656574649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (665465553467110520698826768257050570148887131743283564712656574649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P03AtanP2 * (q11EdgeS004G025082P03AtanDown ^ 2)) = q11EdgeS004G025082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03AtanDown ^ 2) 2 q11EdgeS004G025082P03AtanP2 q11EdgeS004G025082P03AtanP3 q11EdgeS004G025082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_518c83419b7a22ad : q11EdgeS004G025082P03AtanP4 = N3.frac (5809883713867208497643099397625668667886247808214297762605925555623094865525615616288801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanP4_exact : (q11EdgeS004G025082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G025082P03AtanP4 = N3.frac (5809883713867208497643099397625668667886247808214297762605925555623094865525615616288801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_518c83419b7a22ad
  have hBridge2 : q11EdgeS004G025082P03AtanP3 = N3.frac (665465553467110520698826768257050570148887131743283564712656574649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c0289bdd6c88f30
  have hBridge3 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge10 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (665465553467110520698826768257050570148887131743283564712656574649 : Int) * (8730555148343004219049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5809883713867208497643099397625668667886247808214297762605925555623094865525615616288801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P03AtanP3 * (q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (5809883713867208497643099397625668667886247808214297762605925555623094865525615616288801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5809883713867208497643099397625668667886247808214297762605925555623094865525615616288801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5809883713867208497643099397625668667886247808214297762605925555623094865525615616288801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P03AtanP3 * (q11EdgeS004G025082P03AtanDown ^ 2)) = q11EdgeS004G025082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03AtanDown ^ 2) 3 q11EdgeS004G025082P03AtanP3 q11EdgeS004G025082P03AtanP4 q11EdgeS004G025082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ac88e991705e49f : q11EdgeS004G025082P03AtanP5 = N3.frac (50723510169377530763527832935040208431363057886673804593547478386248564716253362209597439682667647030649570249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanP5_exact : (q11EdgeS004G025082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G025082P03AtanP5 = N3.frac (50723510169377530763527832935040208431363057886673804593547478386248564716253362209597439682667647030649570249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ac88e991705e49f
  have hBridge2 : q11EdgeS004G025082P03AtanP4 = N3.frac (5809883713867208497643099397625668667886247808214297762605925555623094865525615616288801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_518c83419b7a22ad
  have hBridge3 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge10 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5809883713867208497643099397625668667886247808214297762605925555623094865525615616288801 : Int) * (8730555148343004219049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (50723510169377530763527832935040208431363057886673804593547478386248564716253362209597439682667647030649570249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P03AtanP4 * (q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (50723510169377530763527832935040208431363057886673804593547478386248564716253362209597439682667647030649570249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50723510169377530763527832935040208431363057886673804593547478386248564716253362209597439682667647030649570249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (50723510169377530763527832935040208431363057886673804593547478386248564716253362209597439682667647030649570249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P03AtanP4 * (q11EdgeS004G025082P03AtanDown ^ 2)) = q11EdgeS004G025082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03AtanDown ^ 2) 4 q11EdgeS004G025082P03AtanP4 q11EdgeS004G025082P03AtanP5 q11EdgeS004G025082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c6577df99b232bda : q11EdgeS004G025082P03AtanP6 = N3.frac (442844402851287731156117642126291078335488557929935856279949113696296520779475346432605202811057011007507817972160931462445709473201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanP6_exact : (q11EdgeS004G025082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G025082P03AtanP6 = N3.frac (442844402851287731156117642126291078335488557929935856279949113696296520779475346432605202811057011007507817972160931462445709473201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c6577df99b232bda
  have hBridge2 : q11EdgeS004G025082P03AtanP5 = N3.frac (50723510169377530763527832935040208431363057886673804593547478386248564716253362209597439682667647030649570249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ac88e991705e49f
  have hBridge3 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93437439757 : Int) * (93437439757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8730555148343004219049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P03AtanDown ^ 2) = (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanDown) := pow_two q11EdgeS004G025082P03AtanDown
  have hBridge10 : (q11EdgeS004G025082P03AtanDown ^ 2) = N3.frac (8730555148343004219049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50723510169377530763527832935040208431363057886673804593547478386248564716253362209597439682667647030649570249 : Int) * (8730555148343004219049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (442844402851287731156117642126291078335488557929935856279949113696296520779475346432605202811057011007507817972160931462445709473201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P03AtanP5 * (q11EdgeS004G025082P03AtanDown ^ 2)) = N3.frac (442844402851287731156117642126291078335488557929935856279949113696296520779475346432605202811057011007507817972160931462445709473201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442844402851287731156117642126291078335488557929935856279949113696296520779475346432605202811057011007507817972160931462445709473201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (442844402851287731156117642126291078335488557929935856279949113696296520779475346432605202811057011007507817972160931462445709473201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P03AtanP5 * (q11EdgeS004G025082P03AtanDown ^ 2)) = q11EdgeS004G025082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P03AtanDown ^ 2) 5 q11EdgeS004G025082P03AtanP5 q11EdgeS004G025082P03AtanP6 q11EdgeS004G025082P03AtanP5_exact hBridge19
def q11EdgeS004G025082P03AtanSeries : QI := ⟨((13107601892893602664199959719178616360949131163232554745945614714792707461632251926162343271558066575853360357391267836051205519280564817343416078739805145114523 : Rat) / (45045 * 2 ^ 520)), ((13107601893034508578902130662167520134737411228316563833427127856703510548329762297258277196536090801612598037974342420192051489149821126156715041975946109540453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G025082P03AtanShifted : QI := ⟨((8086516755317439283697501556206245978077083343314831939802807439472253209295260882668512048430901298636753445765450075738994660634131367550248329995187150852009712304720225963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1617303351066175423780073113752258324779043528820576704546435358714654054540261686847793907514207945544938885527790031061863761496229558277933730543922390011866913975687595281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G025082P03AtanPositive : QI := ⟨((3014971244625923962214520611820821366606843033965808607031121106619869376296678643673927282025769524752396479671780587820182081595716860803487023851800598816830069970741607151 : Rat) / (859165191650390625 * 2 ^ 520)), ((15074856223143057646349192011625493334119721535563894219990774207682368871610578199778039072698510335512281830886813195050665400168863699556160537643982497056518799190057507157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G025082P03AtanValue : QI := ⟨((140513675833 : Rat) / 137438953472), ((562054703333 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1376d4afc7b8d819 : q11EdgeS004G025082P03AtanSeries.lo = N3.frac (13107601892893602664199959719178616360949131163232554745945614714792707461632251926162343271558066575853360357391267836051205519280564817343416078739805145114523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d474a05a0464d8e4 : q11EdgeS004G025082P03AtanSeries.hi = N3.frac (13107601893034508578902130662167520134737411228316563833427127856703510548329762297258277196536090801612598037974342420192051489149821126156715041975946109540453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanSeries_exact : atser q11EdgeS004G025082P03AtanRatio = q11EdgeS004G025082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082P03AtanRatio q11EdgeS004G025082P03AtanDown q11EdgeS004G025082P03AtanUp q11EdgeS004G025082P03AtanH0 q11EdgeS004G025082P03AtanP6 q11EdgeS004G025082P03AtanSeries
    q11EdgeS004G025082P03AtanDown_exact q11EdgeS004G025082P03AtanUp_exact q11EdgeS004G025082P03AtanH0_exact q11EdgeS004G025082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P03AtanDown = N3.frac (93437439757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G025082P03AtanUp = N3.frac (46718719879) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G025082P03AtanH0 = N3.frac (8926049830414269543048997774139194962316955585756729422663213992922570057521102160154168355078177581983520157850342504175533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99982d175ecba40f
  have hBridge7 : q11EdgeS004G025082P03AtanP6 = N3.frac (442844402851287731156117642126291078335488557929935856279949113696296520779475346432605202811057011007507817972160931462445709473201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c6577df99b232bda
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (93437439757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93437439757 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G025082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (93437439757 : Int) * (8926049830414269543048997774139194962316955585756729422663213992922570057521102160154168355078177581983520157850342504175533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (834027243297313376781800647620358121823968422683789052687443447963702064115240007845647671510053002841933093315936508355717885640865481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanH0) = N3.frac (834027243297313376781800647620358121823968422683789052687443447963702064115240007845647671510053002841933093315936508355717885640865481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (93437439757 : Int) * (442844402851287731156117642126291078335488557929935856279949113696296520779475346432605202811057011007507817972160931462445709473201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (41378247213141836409772954148180208017818779966741186198031955438023249754340926364363253498222906519506497616480308936631276886785342643452157 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanP6) = N3.frac (41378247213141836409772954148180208017818779966741186198031955438023249754340926364363253498222906519506497616480308936631276886785342643452157) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (41378247213141836409772954148180208017818779966741186198031955438023249754340926364363253498222906519506497616480308936631276886785342643452157 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (41378247213141836409772954148180208017818779966741186198031955438023249754340926364363253498222906519506497616480308936631276886785342643452157 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanP6) / (13 : Rat)) = N3.frac (41378247213141836409772954148180208017818779966741186198031955438023249754340926364363253498222906519506497616480308936631276886785342643452157) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((834027243297313376781800647620358121823968422683789052687443447963702064115240007845647671510053002841933093315936508355717885640865481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (41378247213141836409772954148180208017818779966741186198031955438023249754340926364363253498222906519506497616480308936631276886785342643452157 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13107601892893602664199959719178616360949131163232554745945614714792707461632251926162343271558066575853360357391267836051205519280564817343416078739805145114523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanH0) - ((q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanP6) / (13 : Rat))) = N3.frac (13107601892893602664199959719178616360949131163232554745945614714792707461632251926162343271558066575853360357391267836051205519280564817343416078739805145114523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((834027243297313376781800647620358121823968422683789052687443447963702064115240007845647671510053002841933093315936508355717885640865481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (41378247213141836409772954148180208017818779966741186198031955438023249754340926364363253498222906519506497616480308936631276886785342643452157 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13107601892893889415453146792104936087521378052074118230090784231213059823083437427283140854177771613200103042133448016079687727821495672092241501164324268562533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanH0) + ((q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanP6) / (13 : Rat))) = N3.frac (13107601892893889415453146792104936087521378052074118230090784231213059823083437427283140854177771613200103042133448016079687727821495672092241501164324268562533) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46718719879 : Int) * 1099511627776 - (93437439757 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G025082P03AtanUp - q11EdgeS004G025082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13107601892893889415453146792104936087521378052074118230090784231213059823083437427283140854177771613200103042133448016079687727821495672092241501164324268562533 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13107601893034508578902130662167520134737411228316563833427127856703510548329762297258277196536090801612598037974342420192051489149821126156715041975946109540453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanH0) + ((q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P03AtanUp - q11EdgeS004G025082P03AtanDown)) = N3.frac (13107601893034508578902130662167520134737411228316563833427127856703510548329762297258277196536090801612598037974342420192051489149821126156715041975946109540453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G025082P03AtanSeries.lo = N3.frac (13107601892893602664199959719178616360949131163232554745945614714792707461632251926162343271558066575853360357391267836051205519280564817343416078739805145114523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1376d4afc7b8d819
  have hBridge52 : q11EdgeS004G025082P03AtanSeries.hi = N3.frac (13107601893034508578902130662167520134737411228316563833427127856703510548329762297258277196536090801612598037974342420192051489149821126156715041975946109540453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d474a05a0464d8e4
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13107601892893602664199959719178616360949131163232554745945614714792707461632251926162343271558066575853360357391267836051205519280564817343416078739805145114523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13107601892893602664199959719178616360949131163232554745945614714792707461632251926162343271558066575853360357391267836051205519280564817343416078739805145114523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanH0) - ((q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanP6) / (13 : Rat))) = q11EdgeS004G025082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13107601893034508578902130662167520134737411228316563833427127856703510548329762297258277196536090801612598037974342420192051489149821126156715041975946109540453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13107601893034508578902130662167520134737411228316563833427127856703510548329762297258277196536090801612598037974342420192051489149821126156715041975946109540453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanH0) + ((q11EdgeS004G025082P03AtanDown * q11EdgeS004G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P03AtanUp - q11EdgeS004G025082P03AtanDown)) = q11EdgeS004G025082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_63b8976aae5935f4 : q11EdgeS004G025082P03AtanShifted.lo = N3.frac (8086516755317439283697501556206245978077083343314831939802807439472253209295260882668512048430901298636753445765450075738994660634131367550248329995187150852009712304720225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_730e4b78d095d81b : q11EdgeS004G025082P03AtanShifted.hi = N3.frac (1617303351066175423780073113752258324779043528820576704546435358714654054540261686847793907514207945544938885527790031061863761496229558277933730543922390011866913975687595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanShifted_exact : atanS q11EdgeS004G025082P03AtanReduced = q11EdgeS004G025082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082P03AtanReduced q11EdgeS004G025082P03AtanRatio q11EdgeS004G025082P03AtanIndex q11EdgeS004G025082P03AtanSeries q11EdgeS004G025082P03AtanShifted
    q11EdgeS004G025082P03AtanIndex_exact q11EdgeS004G025082P03AtanRatio_exact q11EdgeS004G025082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082P03AtanSeries.lo = N3.frac (13107601892893602664199959719178616360949131163232554745945614714792707461632251926162343271558066575853360357391267836051205519280564817343416078739805145114523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1376d4afc7b8d819
  have hBridge9 : q11EdgeS004G025082P03AtanSeries.hi = N3.frac (13107601893034508578902130662167520134737411228316563833427127856703510548329762297258277196536090801612598037974342420192051489149821126156715041975946109540453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d474a05a0464d8e4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13107601892893602664199959719178616360949131163232554745945614714792707461632251926162343271558066575853360357391267836051205519280564817343416078739805145114523 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8086516755317439283697501556206245978077083343314831939802807439472253209295260882668512048430901298636753445765450075738994660634131367550248329995187150852009712304720225963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G025082P03AtanSeries.lo) = N3.frac (8086516755317439283697501556206245978077083343314831939802807439472253209295260882668512048430901298636753445765450075738994660634131367550248329995187150852009712304720225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13107601893034508578902130662167520134737411228316563833427127856703510548329762297258277196536090801612598037974342420192051489149821126156715041975946109540453 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1617303351066175423780073113752258324779043528820576704546435358714654054540261686847793907514207945544938885527790031061863761496229558277933730543922390011866913975687595281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G025082P03AtanSeries.hi) = N3.frac (1617303351066175423780073113752258324779043528820576704546435358714654054540261686847793907514207945544938885527790031061863761496229558277933730543922390011866913975687595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082P03AtanShifted.lo = N3.frac (8086516755317439283697501556206245978077083343314831939802807439472253209295260882668512048430901298636753445765450075738994660634131367550248329995187150852009712304720225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63b8976aae5935f4
  have hBridge21 : q11EdgeS004G025082P03AtanShifted.hi = N3.frac (1617303351066175423780073113752258324779043528820576704546435358714654054540261686847793907514207945544938885527790031061863761496229558277933730543922390011866913975687595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_730e4b78d095d81b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8086516755317439283697501556206245978077083343314831939802807439472253209295260882668512048430901298636753445765450075738994660634131367550248329995187150852009712304720225963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8086516755317439283697501556206245978077083343314831939802807439472253209295260882668512048430901298636753445765450075738994660634131367550248329995187150852009712304720225963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G025082P03AtanSeries.lo) = q11EdgeS004G025082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1617303351066175423780073113752258324779043528820576704546435358714654054540261686847793907514207945544938885527790031061863761496229558277933730543922390011866913975687595281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1617303351066175423780073113752258324779043528820576704546435358714654054540261686847793907514207945544938885527790031061863761496229558277933730543922390011866913975687595281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G025082P03AtanSeries.hi) = q11EdgeS004G025082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6172edbfe70f886f : q11EdgeS004G025082P03AtanPositive.lo = N3.frac (3014971244625923962214520611820821366606843033965808607031121106619869376296678643673927282025769524752396479671780587820182081595716860803487023851800598816830069970741607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d2c4f13b4f4a6ee : q11EdgeS004G025082P03AtanPositive.hi = N3.frac (15074856223143057646349192011625493334119721535563894219990774207682368871610578199778039072698510335512281830886813195050665400168863699556160537643982497056518799190057507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P03AtanPositive_exact : atanP q11EdgeS004G025082P03AtanMagnitude = q11EdgeS004G025082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082P03AtanMagnitude q11EdgeS004G025082P03AtanReduced q11EdgeS004G025082P03AtanShifted q11EdgeS004G025082P03AtanPositive
    q11EdgeS004G025082P03AtanReduced_exact q11EdgeS004G025082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P03AtanMagnitude = N3.frac (2042591098431433177071) (1247900517387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247900517387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247900517387499999999 rfl
  have hInt7 : (1 : Int) * 1247900517387500000000 < (2042591098431433177071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794690581043933177070 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082P03AtanShifted.lo = N3.frac (8086516755317439283697501556206245978077083343314831939802807439472253209295260882668512048430901298636753445765450075738994660634131367550248329995187150852009712304720225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63b8976aae5935f4
  have hBridge24 : q11EdgeS004G025082P03AtanShifted.hi = N3.frac (1617303351066175423780073113752258324779043528820576704546435358714654054540261686847793907514207945544938885527790031061863761496229558277933730543922390011866913975687595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_730e4b78d095d81b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1617303351066175423780073113752258324779043528820576704546435358714654054540261686847793907514207945544938885527790031061863761496229558277933730543922390011866913975687595281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3014971244625923962214520611820821366606843033965808607031121106619869376296678643673927282025769524752396479671780587820182081595716860803487023851800598816830069970741607151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P03AtanShifted.hi) = N3.frac (3014971244625923962214520611820821366606843033965808607031121106619869376296678643673927282025769524752396479671780587820182081595716860803487023851800598816830069970741607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8086516755317439283697501556206245978077083343314831939802807439472253209295260882668512048430901298636753445765450075738994660634131367550248329995187150852009712304720225963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15074856223143057646349192011625493334119721535563894219990774207682368871610578199778039072698510335512281830886813195050665400168863699556160537643982497056518799190057507157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P03AtanShifted.lo) = N3.frac (15074856223143057646349192011625493334119721535563894219990774207682368871610578199778039072698510335512281830886813195050665400168863699556160537643982497056518799190057507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082P03AtanPositive.lo = N3.frac (3014971244625923962214520611820821366606843033965808607031121106619869376296678643673927282025769524752396479671780587820182081595716860803487023851800598816830069970741607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6172edbfe70f886f
  have hBridge46 : q11EdgeS004G025082P03AtanPositive.hi = N3.frac (15074856223143057646349192011625493334119721535563894219990774207682368871610578199778039072698510335512281830886813195050665400168863699556160537643982497056518799190057507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d2c4f13b4f4a6ee
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3014971244625923962214520611820821366606843033965808607031121106619869376296678643673927282025769524752396479671780587820182081595716860803487023851800598816830069970741607151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3014971244625923962214520611820821366606843033965808607031121106619869376296678643673927282025769524752396479671780587820182081595716860803487023851800598816830069970741607151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P03AtanShifted.hi) = q11EdgeS004G025082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15074856223143057646349192011625493334119721535563894219990774207682368871610578199778039072698510335512281830886813195050665400168863699556160537643982497056518799190057507157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15074856223143057646349192011625493334119721535563894219990774207682368871610578199778039072698510335512281830886813195050665400168863699556160537643982497056518799190057507157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P03AtanShifted.lo) = q11EdgeS004G025082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082P03AtanValue_exact : atanI q11EdgeS004G025082P03AtanArgument = q11EdgeS004G025082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082P03AtanArgument q11EdgeS004G025082P03AtanMagnitude q11EdgeS004G025082P03AtanPositive q11EdgeS004G025082P03AtanValue
    q11EdgeS004G025082P03AtanMagnitude_exact q11EdgeS004G025082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P03AtanArgument = N3.frac (2042591098431433177071) (1247900517387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1247900517387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247900517387499999999 rfl
  have hInt7 : (0 : Int) * 1247900517387500000000 ≤ (2042591098431433177071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2042591098431433177071 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P03AtanPositive.lo = N3.frac (3014971244625923962214520611820821366606843033965808607031121106619869376296678643673927282025769524752396479671780587820182081595716860803487023851800598816830069970741607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6172edbfe70f886f
  have hBridge10 : q11EdgeS004G025082P03AtanPositive.hi = N3.frac (15074856223143057646349192011625493334119721535563894219990774207682368871610578199778039072698510335512281830886813195050665400168863699556160537643982497056518799190057507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d2c4f13b4f4a6ee
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1124109406664 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3014971244625923962214520611820821366606843033965808607031121106619869376296678643673927282025769524752396479671780587820182081595716860803487023851800598816830069970741607151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 384790070974635371599799085631723389035051619955276936423884123450230073736462350195441548897565007440107261395523956098329234153276836691742774031870800314081172486331826176 rfl
  have hInt13 : (3014971244625923962214520611820821366606843033965808607031121106619869376296678643673927282025769524752396479671780587820182081595716860803487023851800598816830069970741607151 : Int) * 1099511627776 < ((1124109406664 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2564207527678998839095083512240260687196921199324920132421613070067576863444508956298896477278842047737126552334994911873874592268911313910000896473398038085918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G025082P03AtanPositive.lo) = N3.frac (1124109406664) 1099511627776 := root129_rdn_cert (1124109406664 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1124109406666 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15074856223143057646349192011625493334119721535563894219990774207682368871610578199778039072698510335512281830886813195050665400168863699556160537643982497056518799190057507157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1954018500353080176173033699756991714351610654613954980194881067606275859790563784527832805467800875486055309284925772146892751672780643225445859177273889405000089241839992831 rfl
  have hInt17 : (15074856223143057646349192011625493334119721535563894219990774207682368871610578199778039072698510335512281830886813195050665400168863699556160537643982497056518799190057507157 : Int) * 1099511627776 ≤ (1124109406666 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12790969492915090877301379289602928666808253441787030364032604899982758826114292747943857325414234400400113759367668567714126380438160109783272493349070302594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G025082P03AtanPositive.hi) = N3.frac (1124109406666) 1099511627776 := root129_rup_cert (1124109406666 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082P03AtanValue.lo = N3.frac (140513675833) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G025082P03AtanValue.hi = N3.frac (562054703333) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124109406664 : Int) * 137438953472 = (140513675833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082P03AtanPositive.lo) = q11EdgeS004G025082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1124109406666 : Int) * 549755813888 = (562054703333 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082P03AtanPositive.hi) = q11EdgeS004G025082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082P03 : EV := ⟨⟨((37848276979 : Rat) / 274877906944), ((151393107927 : Rat) / 1099511627776)⟩, ⟨((1046007448525 : Rat) / 2199023255552), ((523003724269 : Rat) / 1099511627776)⟩, ⟨((140513675833 : Rat) / 137438953472), ((562054703333 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G025082P03AtU_exact : edge q11EdgeS004G025082P03U q11EdgeS004G025082Y = q11EdgeS004G025082P03 := by
  refine q11Edge082_exact q11EdgeS004G025082P03U q11EdgeS004G025082Y q11EdgeS004G025082P03LogArgument q11EdgeS004G025082P03AtanArgument q11EdgeS004G025082P03LogValue q11EdgeS004G025082P03AtanValue q11EdgeS004G025082P03
    q11EdgeS004G025082P03LogArgument_exact q11EdgeS004G025082P03AtanArgument_exact q11EdgeS004G025082P03LogValue_exact q11EdgeS004G025082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P03U = N3.frac (2042591098431433177071) (1487563082518791051250) := rfl
  have hBridge5 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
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
  have hInt17 : 0 < (1487563082518791051250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1487563082518791051249 rfl
  have hInt18 : (0 : Int) * 1487563082518791051250 ≤ (2042591098431433177071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2042591098431433177071 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082P03LogValue.lo = N3.frac (1046007448525) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G025082P03LogValue.hi = N3.frac (523003724269) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1046007448525 : Int) * (2199023255552 : Int) = (1046007448525 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.lo) = N3.frac (1046007448525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (523003724269 : Int) * (1099511627776 : Int) = (523003724269 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.hi) = N3.frac (523003724269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082P03AtanValue.lo = N3.frac (140513675833) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G025082P03AtanValue.hi = N3.frac (562054703333) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1046007448525 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1153015807027 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1153015807027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1487563082518791051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2042591098431433177071 : Int) * (-1153015807027 : Int) * (3271185812559440317735019479040000 : Int) = (-2355139823784085318484741657077917 : Int) * 1487563082518791051250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2355139823784085318484741657077917) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1277806958031031374115241984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (140513675833 : Int) * (1277806958031031374115241984 : Int) = (1095919304825125969039296875 : Int) * 1190050466015032841 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082P03AtanValue.lo) = N3.frac (1095919304825125969039296875) (1277806958031031374115241984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1277806958031031374115241984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2355139823784085318484741657077917 : Int) * 1277806958031031374115241984 + (1095919304825125969039296875 : Int) * 3271185812559440317735019479040000) * (3271185812559440317735019479040000 : Int) = (450413596568237162255858342922083 : Int) * 3271185812559440317735019479040000 * 1277806958031031374115241984 := rfl
  have hBridge57 : ((q11EdgeS004G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P03AtanValue.lo)) = N3.frac (450413596568237162255858342922083) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((523003724269 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-576507903507 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.hi) - (1 : Rat)) = N3.frac (-576507903507) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1487563082518791051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1635592906279720158867509739520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2042591098431433177071 : Int) * (-576507903507 : Int) * (1635592906279720158867509739520000 : Int) = (-1177569911878765817102566512887997 : Int) * 1487563082518791051250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1177569911878765817102566512887997) (1635592906279720158867509739520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (562054703333 : Int) * (5111227832124125496460967936 : Int) = (4383677219308303254390859375 : Int) * 1190050466015032841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082P03AtanValue.hi) = N3.frac (4383677219308303254390859375) (5111227832124125496460967936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1635592906279720158867509739520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1635592906279720158867509739520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1177569911878765817102566512887997 : Int) * 5111227832124125496460967936 + (4383677219308303254390859375 : Int) * 1635592906279720158867509739520000) * (1635592906279720158867509739520000 : Int) = (225206798299891224302508487112003 : Int) * 1635592906279720158867509739520000 * 5111227832124125496460967936 := rfl
  have hBridge77 : ((q11EdgeS004G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P03AtanValue.hi)) = N3.frac (225206798299891224302508487112003) (1635592906279720158867509739520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3271185812559440317735019479040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (151393107916 : Int) * 3271185812559440317735019479040000 ≤ (450413596568237162255858342922083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1085513543334702135664667585937408 rfl
  have hInt80 : (450413596568237162255858342922083 : Int) * 1099511627776 < ((151393107916 : Int)+1) * 3271185812559440317735019479040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185672269224738182070351893102591 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P03AtanValue.lo))) = N3.frac (151393107916) 1099511627776 := root129_rdn_cert (151393107916 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1635592906279720158867509739520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((151393107927 : Int)-1) * 1635592906279720158867509739520000 < (225206798299891224302508487112003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1529032280081868974566028322275327 rfl
  have hInt84 : (225206798299891224302508487112003 : Int) * 1099511627776 ≤ (151393107927 : Int) * 1635592906279720158867509739520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106560626197851184301481417244672 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P03AtanValue.hi))) = N3.frac (151393107927) 1099511627776 := root129_rup_cert (151393107927 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082P03.g.lo = N3.frac (37848276979) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (151393107916 : Int) * 274877906944 = (37848276979 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P03AtanValue.lo))) = q11EdgeS004G025082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082P03.g.hi = N3.frac (151393107927) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (151393107927 : Int) * 1099511627776 = (151393107927 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P03AtanValue.hi))) = q11EdgeS004G025082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082P03.l.lo = N3.frac (1046007448525) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046007448525 : Int) * 2199023255552 = (1046007448525 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.lo) = q11EdgeS004G025082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082P03.l.hi = N3.frac (523003724269) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (523003724269 : Int) * 1099511627776 = (523003724269 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P03LogValue.hi) = q11EdgeS004G025082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082P03.a.lo = N3.frac (140513675833) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (140513675833 : Int) * 137438953472 = (140513675833 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G025082P03AtanValue.lo = q11EdgeS004G025082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082P03.a.hi = N3.frac (562054703333) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (562054703333 : Int) * 549755813888 = (562054703333 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G025082P03AtanValue.hi = q11EdgeS004G025082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082P03_exact : edge (q11EdgeS004G025082X - pinnedEdge 3) q11EdgeS004G025082Y = q11EdgeS004G025082P03 := by
  rw [q11EdgeS004G025082P03U_exact]
  exact q11EdgeS004G025082P03AtU_exact

end Li2Lean.P0.Q11Data
end
