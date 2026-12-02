/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G003.Coordinates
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
def q11EdgeS004G003082P01U : Rat := ((199213191348602756167 : Rat) / 107476787226575102500)
def q11EdgeS004G003082P01LogArgument : Rat := ((43606797596783265518394879401228856531889 : Rat) / 11551259792546497113127612072885506250000)
def q11EdgeS004G003082P01AtanArgument : Rat := ((199213191348602756167 : Rat) / 62617106205000000000)
theorem q11EdgeS004G003082P01U_exact : q11EdgeS004G003082X - pinnedEdge 1 = q11EdgeS004G003082P01U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 32 - (12 : Int) * 214953574453150205000) * (107476787226575102500 : Int) = (199213191348602756167 : Int) * 214953574453150205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G003082X - pinnedEdge 1) = N3.frac (199213191348602756167) (107476787226575102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082P01U = N3.frac (199213191348602756167) (107476787226575102500) := rfl
  have hInt9 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199213191348602756167 : Int) * 107476787226575102500 = (199213191348602756167 : Int) * 107476787226575102500 := rfl
  have hBridge12 : (q11EdgeS004G003082X - pinnedEdge 1) = q11EdgeS004G003082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082P01LogArgument_exact : q11EdgeS004G003082P01U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082P01LogArgument := by
  have hBridge1 : q11EdgeS004G003082P01U = N3.frac (199213191348602756167) (107476787226575102500) := rfl
  have hInt2 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199213191348602756167 : Int) * (199213191348602756167 : Int) * (11551259792546497113127612072885506250000 : Int) = (39685895607295016016369879401228856531889 : Int) * 107476787226575102500 * 107476787226575102500 := rfl
  have hBridge6 : (q11EdgeS004G003082P01U * q11EdgeS004G003082P01U) = N3.frac (39685895607295016016369879401228856531889) (11551259792546497113127612072885506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01U ^ 2) = (q11EdgeS004G003082P01U * q11EdgeS004G003082P01U) := pow_two q11EdgeS004G003082P01U
  have hBridge8 : (q11EdgeS004G003082P01U ^ 2) = N3.frac (39685895607295016016369879401228856531889) (11551259792546497113127612072885506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt10 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25046842482000000 : Int) * (25046842482000000 : Int) * (1848201566807439538100417931661681 : Int) = (627344318318119920324000000000000 : Int) * 42990714890630041 * 42990714890630041 := rfl
  have hBridge14 : (q11EdgeS004G003082Y * q11EdgeS004G003082Y) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G003082Y ^ 2) = (q11EdgeS004G003082Y * q11EdgeS004G003082Y) := pow_two q11EdgeS004G003082Y
  have hBridge16 : (q11EdgeS004G003082Y ^ 2) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := hBridge15.trans hBridge14
  have hInt17 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39685895607295016016369879401228856531889 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 11551259792546497113127612072885506250000) * (11551259792546497113127612072885506250000 : Int) = (43606797596783265518394879401228856531889 : Int) * 11551259792546497113127612072885506250000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082P01U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (43606797596783265518394879401228856531889) (11551259792546497113127612072885506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082P01LogArgument = N3.frac (43606797596783265518394879401228856531889) (11551259792546497113127612072885506250000) := rfl
  have hInt23 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43606797596783265518394879401228856531889 : Int) * 11551259792546497113127612072885506250000 = (43606797596783265518394879401228856531889 : Int) * 11551259792546497113127612072885506250000 := rfl
  have hBridge26 : ((q11EdgeS004G003082P01U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082P01AtanArgument_exact : q11EdgeS004G003082P01U / q11EdgeS004G003082Y = q11EdgeS004G003082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G003082P01U = N3.frac (199213191348602756167) (107476787226575102500) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199213191348602756167 : Int) * 42990714890630041 * (62617106205000000000 : Int) = (199213191348602756167 : Int) * 107476787226575102500 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082P01U / q11EdgeS004G003082Y) = N3.frac (199213191348602756167) (62617106205000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082P01AtanArgument = N3.frac (199213191348602756167) (62617106205000000000) := rfl
  have hInt10 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199213191348602756167 : Int) * 62617106205000000000 = (199213191348602756167 : Int) * 62617106205000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082P01U / q11EdgeS004G003082Y) = q11EdgeS004G003082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082P01LogK : Int := 2
def q11EdgeS004G003082P01LogDown : Rat := ((1037682942571 : Rat) / 1099511627776)
def q11EdgeS004G003082P01LogUp : Rat := ((259420735643 : Rat) / 274877906944)
def q11EdgeS004G003082P01LogY : Rat := ((-61828685205 : Rat) / 2137194570347)
theorem q11EdgeS004G003082P01LogK_exact : logRed q11EdgeS004G003082P01LogArgument = q11EdgeS004G003082P01LogK := by
  have hBridge1 : q11EdgeS004G003082P01LogArgument = N3.frac (43606797596783265518394879401228856531889) (11551259792546497113127612072885506250000) := rfl
  have hInt2 : (11551259792546497113127612072885506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2544466820803765994410245322423698167009 : Int) * 43606797596783265518394879401228856531889 + (-9605536680779642256542472204564097074649 : Int) * 11551259792546497113127612072885506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082P01LogArgument.num = (43606797596783265518394879401228856531889 : Int) ∧ q11EdgeS004G003082P01LogArgument.den = (11551259792546497113127612072885506250000 : Nat) := N3.canonical hInt2 (2544466820803765994410245322423698167009) (-9605536680779642256542472204564097074649) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 43606797596783265518394879401228856531889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (43606797596783265518394879401228856531889 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 43606797596783265518394879401228856531889 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 11551259792546497113127612072885506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (11551259792546497113127612072885506250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 11551259792546497113127612072885506250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43606797596783265518394879401228856531889 : Int) * 1 * (46205039170185988452510448291542025000000 : Int) = (43606797596783265518394879401228856531889 : Int) * 11551259792546497113127612072885506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082P01LogArgument / pow2z (2 : Int)) = N3.frac (43606797596783265518394879401228856531889) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (43606797596783265518394879401228856531889 : Int) * 3 ≤ (4 : Int) * 46205039170185988452510448291542025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53999763890394157254857154962481530404333 rfl
  have hBridge42 : (q11EdgeS004G003082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt45 : (2 : Int) * 46205039170185988452510448291542025000000 ≤ (43606797596783265518394879401228856531889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38410314449977819650163741620602519595667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G003082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 133 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G003082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 43606797596783265518394879401228856531889 : Int) - (Nat.log2 11551259792546497113127612072885506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G003082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G003082P01LogDown_exact : rdn (q11EdgeS004G003082P01LogArgument / pow2z q11EdgeS004G003082P01LogK) = q11EdgeS004G003082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P01LogArgument = N3.frac (43606797596783265518394879401228856531889) (11551259792546497113127612072885506250000) := rfl
  have hInt10 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43606797596783265518394879401228856531889 : Int) * 1 * (46205039170185988452510448291542025000000 : Int) = (43606797596783265518394879401228856531889 : Int) * 11551259792546497113127612072885506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P01LogArgument / pow2z q11EdgeS004G003082P01LogK) = N3.frac (43606797596783265518394879401228856531889) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (46205039170185988452510448291542025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1037682942571 : Int) * 46205039170185988452510448291542025000000 ≤ (43606797596783265518394879401228856531889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10820620851897645898684066972398167148864 rfl
  have hInt18 : (43606797596783265518394879401228856531889 : Int) * 1099511627776 < ((1037682942571 : Int)+1) * 46205039170185988452510448291542025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35384418318288342553826381319143857851135 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082P01LogArgument / pow2z q11EdgeS004G003082P01LogK)) = N3.frac (1037682942571) 1099511627776 := root129_rdn_cert (1037682942571 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P01LogDown = N3.frac (1037682942571) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1037682942571 : Int) * 1099511627776 = (1037682942571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082P01LogArgument / pow2z q11EdgeS004G003082P01LogK)) = q11EdgeS004G003082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P01LogUp_exact : rup (q11EdgeS004G003082P01LogArgument / pow2z q11EdgeS004G003082P01LogK) = q11EdgeS004G003082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P01LogArgument = N3.frac (43606797596783265518394879401228856531889) (11551259792546497113127612072885506250000) := rfl
  have hInt10 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43606797596783265518394879401228856531889 : Int) * 1 * (46205039170185988452510448291542025000000 : Int) = (43606797596783265518394879401228856531889 : Int) * 11551259792546497113127612072885506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P01LogArgument / pow2z q11EdgeS004G003082P01LogK) = N3.frac (43606797596783265518394879401228856531889) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (46205039170185988452510448291542025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1037682942572 : Int)-1) * 46205039170185988452510448291542025000000 < (43606797596783265518394879401228856531889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10820620851897645898684066972398167148863 rfl
  have hInt18 : (43606797596783265518394879401228856531889 : Int) * 1099511627776 ≤ (1037682942572 : Int) * 46205039170185988452510448291542025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35384418318288342553826381319143857851136 rfl
  have hBridge19 : (rup (q11EdgeS004G003082P01LogArgument / pow2z q11EdgeS004G003082P01LogK)) = N3.frac (1037682942572) 1099511627776 := root129_rup_cert (1037682942572 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P01LogUp = N3.frac (259420735643) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1037682942572 : Int) * 274877906944 = (259420735643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082P01LogArgument / pow2z q11EdgeS004G003082P01LogK)) = q11EdgeS004G003082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P01LogY_exact : logCoordinate q11EdgeS004G003082P01LogDown = q11EdgeS004G003082P01LogY := by
  have hBridge1 : q11EdgeS004G003082P01LogDown = N3.frac (1037682942571) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1037682942571 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-61828685205 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082P01LogDown - (1 : Rat)) = N3.frac (-61828685205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1037682942571 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2137194570347 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082P01LogDown + (1 : Rat)) = N3.frac (2137194570347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-61828685205 : Int) * 1099511627776 * (2137194570347 : Int) = (-61828685205 : Int) * 1099511627776 * (2137194570347 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082P01LogDown - (1 : Rat)) / (q11EdgeS004G003082P01LogDown + (1 : Rat))) = N3.frac (-61828685205) (2137194570347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082P01LogDown = ((q11EdgeS004G003082P01LogDown - (1 : Rat)) / (q11EdgeS004G003082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082P01LogDown = N3.frac (-61828685205) (2137194570347) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt23 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-61828685205 : Int) * 2137194570347 = (-61828685205 : Int) * 2137194570347 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082P01LogDown = q11EdgeS004G003082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082P01LogH0 : Rat := ((21875324775612487398094088841270728905474106082292652597081321054281830981145309550629355077252548496305583391342090653204964 : Rat) / 21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539)
def q11EdgeS004G003082P01LogH1 : Rat := ((4790306963642309623546490540323137371213806475088747522313550123241581991402119887887901189160891531 : Rat) / 14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713)
def q11EdgeS004G003082P01LogH2 : Rat := ((1048858194465199255519144499680614090588797916535792633871683729939676541344 : Rat) / 5241155711108522492011623009078626675249785543126891614730015769250533486095)
def q11EdgeS004G003082P01LogH3 : Rat := ((229642221339070443714809479537037503629419039760391 : Rat) / 1606449115738257449432734917787079618276456069080637)
def q11EdgeS004G003082P01LogH4 : Rat := ((50278012023555288121732724 : Rat) / 452192462520549095238340491)
def q11EdgeS004G003082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P01LogP1 : Rat := ((3822786314178985892025 : Rat) / 4567600631520697931700409)
def q11EdgeS004G003082P01LogP2 : Rat := ((14613695203874156232896539441243984958600625 : Rat) / 20862975529068278564061492438793241795798130767281)
def q11EdgeS004G003082P01LogP3 : Rat := ((55865034024953209497261567643137913595986975565327065561347515625 : Rat) / 95293740201973136218393145619611394095450646238670756631454832168191517929)
def q11EdgeS004G003082P01LogP4 : Rat := ((213560087511734516704469567575126915588610451848459823443541953619524598695158250390625 : Rat) / 435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961)
def q11EdgeS004G003082P01LogP5 : Rat := ((816394579794725267623475510683025088582073396792862534693163423602957762872295005411349454400954320322265625 : Rat) / 1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049)
def q11EdgeS004G003082P01LogP6 : Rat := ((3120902026609179794569943430768623716860531509508563439857367600040029870870945011073158782257837828422080971756814548359619140625 : Rat) / 9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041)
theorem q11EdgeS004G003082P01LogH6_exact : hsum (q11EdgeS004G003082P01LogY ^ 2) 6 0 = q11EdgeS004G003082P01LogH6 := by
  have hBridge1 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt2 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge6 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge8 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082P01LogH5_exact : hsum (q11EdgeS004G003082P01LogY ^ 2) 5 1 = q11EdgeS004G003082P01LogH5 := by
  have hBridge1 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt2 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge6 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge8 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3822786314178985892025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4567600631520697931700409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH6)) = q11EdgeS004G003082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 5 0 q11EdgeS004G003082P01LogH6 q11EdgeS004G003082P01LogH5 q11EdgeS004G003082P01LogH6_exact hBridge32
theorem q11EdgeS004G003082P01LogH4_exact : hsum (q11EdgeS004G003082P01LogY ^ 2) 4 2 = q11EdgeS004G003082P01LogH4 := by
  have hBridge1 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt2 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge6 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge8 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P01LogH4 = N3.frac (50278012023555288121732724) (452192462520549095238340491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50243606946727677248704499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3822786314178985892025 : Int) * (1 : Int) * (50243606946727677248704499 : Int) = (3822786314178985892025 : Int) * 4567600631520697931700409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH5) = N3.frac (3822786314178985892025) (50243606946727677248704499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50243606946727677248704499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (452192462520549095238340491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50243606946727677248704499 + (3822786314178985892025 : Int) * 9) * (452192462520549095238340491 : Int) = (50278012023555288121732724 : Int) * 9 * 50243606946727677248704499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH5)) = N3.frac (50278012023555288121732724) (452192462520549095238340491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (452192462520549095238340491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (452192462520549095238340491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50278012023555288121732724 : Int) * 452192462520549095238340491 = (50278012023555288121732724 : Int) * 452192462520549095238340491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH5)) = q11EdgeS004G003082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 4 1 q11EdgeS004G003082P01LogH5 q11EdgeS004G003082P01LogH4 q11EdgeS004G003082P01LogH5_exact hBridge32
theorem q11EdgeS004G003082P01LogH3_exact : hsum (q11EdgeS004G003082P01LogY ^ 2) 3 3 = q11EdgeS004G003082P01LogH3 := by
  have hBridge1 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt2 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge6 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge8 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P01LogH3 = N3.frac (229642221339070443714809479537037503629419039760391) (1606449115738257449432734917787079618276456069080637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P01LogH4 = N3.frac (50278012023555288121732724) (452192462520549095238340491) := rfl
  have hInt19 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (452192462520549095238340491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (229492730819751064204676416826725659753779438440091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3822786314178985892025 : Int) * (50278012023555288121732724 : Int) * (229492730819751064204676416826725659753779438440091 : Int) = (21355788474197072876151815758834839377085902900 : Int) * 4567600631520697931700409 * 452192462520549095238340491 := rfl
  have hBridge23 : ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH4) = N3.frac (21355788474197072876151815758834839377085902900) (229492730819751064204676416826725659753779438440091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229492730819751064204676416826725659753779438440091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1606449115738257449432734917787079618276456069080637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 229492730819751064204676416826725659753779438440091 + (21355788474197072876151815758834839377085902900 : Int) * 7) * (1606449115738257449432734917787079618276456069080637 : Int) = (229642221339070443714809479537037503629419039760391 : Int) * 7 * 229492730819751064204676416826725659753779438440091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH4)) = N3.frac (229642221339070443714809479537037503629419039760391) (1606449115738257449432734917787079618276456069080637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1606449115738257449432734917787079618276456069080637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1606449115738257449432734917787079618276456069080637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229642221339070443714809479537037503629419039760391 : Int) * 1606449115738257449432734917787079618276456069080637 = (229642221339070443714809479537037503629419039760391 : Int) * 1606449115738257449432734917787079618276456069080637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH4)) = q11EdgeS004G003082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 3 2 q11EdgeS004G003082P01LogH4 q11EdgeS004G003082P01LogH3 q11EdgeS004G003082P01LogH4_exact hBridge32
theorem q11EdgeS004G003082P01LogH2_exact : hsum (q11EdgeS004G003082P01LogY ^ 2) 2 4 = q11EdgeS004G003082P01LogH2 := by
  have hBridge1 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt2 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge6 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge8 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P01LogH2 = N3.frac (1048858194465199255519144499680614090588797916535792633871683729939676541344) (5241155711108522492011623009078626675249785543126891614730015769250533486095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P01LogH3 = N3.frac (229642221339070443714809479537037503629419039760391) (1606449115738257449432734917787079618276456069080637) := rfl
  have hInt19 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1606449115738257449432734917787079618276456069080637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1048231142221704498402324601815725335049957108625378322946003153850106697219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3822786314178985892025 : Int) * (229642221339070443714809479537037503629419039760391 : Int) * (1048231142221704498402324601815725335049957108625378322946003153850106697219 : Int) = (125410448698951423363979572977751107768161582082862185136115217913968825 : Int) * 4567600631520697931700409 * 1606449115738257449432734917787079618276456069080637 := rfl
  have hBridge23 : ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH3) = N3.frac (125410448698951423363979572977751107768161582082862185136115217913968825) (1048231142221704498402324601815725335049957108625378322946003153850106697219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1048231142221704498402324601815725335049957108625378322946003153850106697219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5241155711108522492011623009078626675249785543126891614730015769250533486095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1048231142221704498402324601815725335049957108625378322946003153850106697219 + (125410448698951423363979572977751107768161582082862185136115217913968825 : Int) * 5) * (5241155711108522492011623009078626675249785543126891614730015769250533486095 : Int) = (1048858194465199255519144499680614090588797916535792633871683729939676541344 : Int) * 5 * 1048231142221704498402324601815725335049957108625378322946003153850106697219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH3)) = N3.frac (1048858194465199255519144499680614090588797916535792633871683729939676541344) (5241155711108522492011623009078626675249785543126891614730015769250533486095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5241155711108522492011623009078626675249785543126891614730015769250533486095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5241155711108522492011623009078626675249785543126891614730015769250533486095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1048858194465199255519144499680614090588797916535792633871683729939676541344 : Int) * 5241155711108522492011623009078626675249785543126891614730015769250533486095 = (1048858194465199255519144499680614090588797916535792633871683729939676541344 : Int) * 5241155711108522492011623009078626675249785543126891614730015769250533486095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH3)) = q11EdgeS004G003082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 2 3 q11EdgeS004G003082P01LogH3 q11EdgeS004G003082P01LogH2 q11EdgeS004G003082P01LogH3_exact hBridge32
theorem q11EdgeS004G003082P01LogH1_exact : hsum (q11EdgeS004G003082P01LogY ^ 2) 1 5 = q11EdgeS004G003082P01LogH1 := by
  have hBridge1 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt2 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge6 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge8 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P01LogH1 = N3.frac (4790306963642309623546490540323137371213806475088747522313550123241581991402119887887901189160891531) (14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P01LogH2 = N3.frac (1048858194465199255519144499680614090588797916535792633871683729939676541344) (5241155711108522492011623009078626675249785543126891614730015769250533486095) := rfl
  have hInt19 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5241155711108522492011623009078626675249785543126891614730015769250533486095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4787901227191519996496795144824175837874191303138158384798867939799163702360342709545176135581462571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3822786314178985892025 : Int) * (1048858194465199255519144499680614090588797916535792633871683729939676541344 : Int) * (4787901227191519996496795144824175837874191303138158384798867939799163702360342709545176135581462571 : Int) = (801912150263209016565131832987177779871723983529712504894061147472763013925726114241684526476320 : Int) * 4567600631520697931700409 * 5241155711108522492011623009078626675249785543126891614730015769250533486095 := rfl
  have hBridge23 : ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH2) = N3.frac (801912150263209016565131832987177779871723983529712504894061147472763013925726114241684526476320) (4787901227191519996496795144824175837874191303138158384798867939799163702360342709545176135581462571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4787901227191519996496795144824175837874191303138158384798867939799163702360342709545176135581462571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4787901227191519996496795144824175837874191303138158384798867939799163702360342709545176135581462571 + (801912150263209016565131832987177779871723983529712504894061147472763013925726114241684526476320 : Int) * 3) * (14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713 : Int) = (4790306963642309623546490540323137371213806475088747522313550123241581991402119887887901189160891531 : Int) * 3 * 4787901227191519996496795144824175837874191303138158384798867939799163702360342709545176135581462571 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH2)) = N3.frac (4790306963642309623546490540323137371213806475088747522313550123241581991402119887887901189160891531) (14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4790306963642309623546490540323137371213806475088747522313550123241581991402119887887901189160891531 : Int) * 14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713 = (4790306963642309623546490540323137371213806475088747522313550123241581991402119887887901189160891531 : Int) * 14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH2)) = q11EdgeS004G003082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 1 4 q11EdgeS004G003082P01LogH2 q11EdgeS004G003082P01LogH1 q11EdgeS004G003082P01LogH2_exact hBridge32
theorem q11EdgeS004G003082P01LogH0_exact : hsum (q11EdgeS004G003082P01LogY ^ 2) 0 6 = q11EdgeS004G003082P01LogH0 := by
  have hBridge1 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt2 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge6 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge8 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P01LogH0 = N3.frac (21875324775612487398094088841270728905474106082292652597081321054281830981145309550629355077252548496305583391342090653204964) (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P01LogH1 = N3.frac (4790306963642309623546490540323137371213806475088747522313550123241581991402119887887901189160891531) (14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713) := rfl
  have hInt19 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3822786314178985892025 : Int) * (4790306963642309623546490540323137371213806475088747522313550123241581991402119887887901189160891531 : Int) * (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 : Int) = (6104106633776038061735034737093155077878679311649054224213709814734077437664610938436122446906063425430775721973434313425 : Int) * 4567600631520697931700409 * 14363703681574559989490385434472527513622573909414475154396603819397491107081028128635528406744387713 := rfl
  have hBridge23 : ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH1) = N3.frac (6104106633776038061735034737093155077878679311649054224213709814734077437664610938436122446906063425430775721973434313425) (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 + (6104106633776038061735034737093155077878679311649054224213709814734077437664610938436122446906063425430775721973434313425 : Int) * 1) * (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 : Int) = (21875324775612487398094088841270728905474106082292652597081321054281830981145309550629355077252548496305583391342090653204964 : Int) * 1 * 21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH1)) = N3.frac (21875324775612487398094088841270728905474106082292652597081321054281830981145309550629355077252548496305583391342090653204964) (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21875324775612487398094088841270728905474106082292652597081321054281830981145309550629355077252548496305583391342090653204964 : Int) * 21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 = (21875324775612487398094088841270728905474106082292652597081321054281830981145309550629355077252548496305583391342090653204964 : Int) * 21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P01LogY ^ 2) * q11EdgeS004G003082P01LogH1)) = q11EdgeS004G003082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 0 5 q11EdgeS004G003082P01LogH1 q11EdgeS004G003082P01LogH0 q11EdgeS004G003082P01LogH1_exact hBridge32
theorem q11EdgeS004G003082P01LogP0_exact : (q11EdgeS004G003082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P01LogP0 := by
  have hBridge1 : q11EdgeS004G003082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082P01LogP1_exact : (q11EdgeS004G003082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P01LogP1 := by
  have hBridge1 : q11EdgeS004G003082P01LogP1 = N3.frac (3822786314178985892025) (4567600631520697931700409) := rfl
  have hBridge2 : q11EdgeS004G003082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt4 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge8 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge10 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3822786314178985892025 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 1 * 4567600631520697931700409 := rfl
  have hBridge15 : (q11EdgeS004G003082P01LogP0 * (q11EdgeS004G003082P01LogY ^ 2)) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3822786314178985892025 : Int) * 4567600631520697931700409 = (3822786314178985892025 : Int) * 4567600631520697931700409 := rfl
  have hBridge19 : (q11EdgeS004G003082P01LogP0 * (q11EdgeS004G003082P01LogY ^ 2)) = q11EdgeS004G003082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 0 q11EdgeS004G003082P01LogP0 q11EdgeS004G003082P01LogP1 q11EdgeS004G003082P01LogP0_exact hBridge19
theorem q11EdgeS004G003082P01LogP2_exact : (q11EdgeS004G003082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P01LogP2 := by
  have hBridge1 : q11EdgeS004G003082P01LogP2 = N3.frac (14613695203874156232896539441243984958600625) (20862975529068278564061492438793241795798130767281) := rfl
  have hBridge2 : q11EdgeS004G003082P01LogP1 = N3.frac (3822786314178985892025) (4567600631520697931700409) := rfl
  have hBridge3 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt4 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge8 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge10 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge9.trans hBridge8
  have hInt11 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20862975529068278564061492438793241795798130767281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3822786314178985892025 : Int) * (3822786314178985892025 : Int) * (20862975529068278564061492438793241795798130767281 : Int) = (14613695203874156232896539441243984958600625 : Int) * 4567600631520697931700409 * 4567600631520697931700409 := rfl
  have hBridge15 : (q11EdgeS004G003082P01LogP1 * (q11EdgeS004G003082P01LogY ^ 2)) = N3.frac (14613695203874156232896539441243984958600625) (20862975529068278564061492438793241795798130767281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20862975529068278564061492438793241795798130767281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20862975529068278564061492438793241795798130767281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14613695203874156232896539441243984958600625 : Int) * 20862975529068278564061492438793241795798130767281 = (14613695203874156232896539441243984958600625 : Int) * 20862975529068278564061492438793241795798130767281 := rfl
  have hBridge19 : (q11EdgeS004G003082P01LogP1 * (q11EdgeS004G003082P01LogY ^ 2)) = q11EdgeS004G003082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 1 q11EdgeS004G003082P01LogP1 q11EdgeS004G003082P01LogP2 q11EdgeS004G003082P01LogP1_exact hBridge19
theorem q11EdgeS004G003082P01LogP3_exact : (q11EdgeS004G003082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P01LogP3 := by
  have hBridge1 : q11EdgeS004G003082P01LogP3 = N3.frac (55865034024953209497261567643137913595986975565327065561347515625) (95293740201973136218393145619611394095450646238670756631454832168191517929) := rfl
  have hBridge2 : q11EdgeS004G003082P01LogP2 = N3.frac (14613695203874156232896539441243984958600625) (20862975529068278564061492438793241795798130767281) := rfl
  have hBridge3 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt4 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge8 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge10 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge9.trans hBridge8
  have hInt11 : (20862975529068278564061492438793241795798130767281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95293740201973136218393145619611394095450646238670756631454832168191517929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14613695203874156232896539441243984958600625 : Int) * (3822786314178985892025 : Int) * (95293740201973136218393145619611394095450646238670756631454832168191517929 : Int) = (55865034024953209497261567643137913595986975565327065561347515625 : Int) * 20862975529068278564061492438793241795798130767281 * 4567600631520697931700409 := rfl
  have hBridge15 : (q11EdgeS004G003082P01LogP2 * (q11EdgeS004G003082P01LogY ^ 2)) = N3.frac (55865034024953209497261567643137913595986975565327065561347515625) (95293740201973136218393145619611394095450646238670756631454832168191517929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95293740201973136218393145619611394095450646238670756631454832168191517929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95293740201973136218393145619611394095450646238670756631454832168191517929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55865034024953209497261567643137913595986975565327065561347515625 : Int) * 95293740201973136218393145619611394095450646238670756631454832168191517929 = (55865034024953209497261567643137913595986975565327065561347515625 : Int) * 95293740201973136218393145619611394095450646238670756631454832168191517929 := rfl
  have hBridge19 : (q11EdgeS004G003082P01LogP2 * (q11EdgeS004G003082P01LogY ^ 2)) = q11EdgeS004G003082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 2 q11EdgeS004G003082P01LogP2 q11EdgeS004G003082P01LogP3 q11EdgeS004G003082P01LogP2_exact hBridge19
theorem q11EdgeS004G003082P01LogP4_exact : (q11EdgeS004G003082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P01LogP4 := by
  have hBridge1 : q11EdgeS004G003082P01LogP4 = N3.frac (213560087511734516704469567575126915588610451848459823443541953619524598695158250390625) (435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961) := rfl
  have hBridge2 : q11EdgeS004G003082P01LogP3 = N3.frac (55865034024953209497261567643137913595986975565327065561347515625) (95293740201973136218393145619611394095450646238670756631454832168191517929) := rfl
  have hBridge3 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt4 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge8 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge10 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge9.trans hBridge8
  have hInt11 : (95293740201973136218393145619611394095450646238670756631454832168191517929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55865034024953209497261567643137913595986975565327065561347515625 : Int) * (3822786314178985892025 : Int) * (435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961 : Int) = (213560087511734516704469567575126915588610451848459823443541953619524598695158250390625 : Int) * 95293740201973136218393145619611394095450646238670756631454832168191517929 * 4567600631520697931700409 := rfl
  have hBridge15 : (q11EdgeS004G003082P01LogP3 * (q11EdgeS004G003082P01LogY ^ 2)) = N3.frac (213560087511734516704469567575126915588610451848459823443541953619524598695158250390625) (435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213560087511734516704469567575126915588610451848459823443541953619524598695158250390625 : Int) * 435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961 = (213560087511734516704469567575126915588610451848459823443541953619524598695158250390625 : Int) * 435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961 := rfl
  have hBridge19 : (q11EdgeS004G003082P01LogP3 * (q11EdgeS004G003082P01LogY ^ 2)) = q11EdgeS004G003082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 3 q11EdgeS004G003082P01LogP3 q11EdgeS004G003082P01LogP4 q11EdgeS004G003082P01LogP3_exact hBridge19
theorem q11EdgeS004G003082P01LogP5_exact : (q11EdgeS004G003082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P01LogP5 := by
  have hBridge1 : q11EdgeS004G003082P01LogP5 = N3.frac (816394579794725267623475510683025088582073396792862534693163423602957762872295005411349454400954320322265625) (1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049) := rfl
  have hBridge2 : q11EdgeS004G003082P01LogP4 = N3.frac (213560087511734516704469567575126915588610451848459823443541953619524598695158250390625) (435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961) := rfl
  have hBridge3 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt4 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge8 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge10 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge9.trans hBridge8
  have hInt11 : (435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213560087511734516704469567575126915588610451848459823443541953619524598695158250390625 : Int) * (3822786314178985892025 : Int) * (1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049 : Int) = (816394579794725267623475510683025088582073396792862534693163423602957762872295005411349454400954320322265625 : Int) * 435263747926501817863345013165834167079471936648923489527169812709014882032758428140470557780132961 * 4567600631520697931700409 := rfl
  have hBridge15 : (q11EdgeS004G003082P01LogP4 * (q11EdgeS004G003082P01LogY ^ 2)) = N3.frac (816394579794725267623475510683025088582073396792862534693163423602957762872295005411349454400954320322265625) (1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (816394579794725267623475510683025088582073396792862534693163423602957762872295005411349454400954320322265625 : Int) * 1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049 = (816394579794725267623475510683025088582073396792862534693163423602957762872295005411349454400954320322265625 : Int) * 1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049 := rfl
  have hBridge19 : (q11EdgeS004G003082P01LogP4 * (q11EdgeS004G003082P01LogY ^ 2)) = q11EdgeS004G003082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 4 q11EdgeS004G003082P01LogP4 q11EdgeS004G003082P01LogP5 q11EdgeS004G003082P01LogP4_exact hBridge19
theorem q11EdgeS004G003082P01LogP6_exact : (q11EdgeS004G003082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P01LogP6 := by
  have hBridge1 : q11EdgeS004G003082P01LogP6 = N3.frac (3120902026609179794569943430768623716860531509508563439857367600040029870870945011073158782257837828422080971756814548359619140625) (9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041) := rfl
  have hBridge2 : q11EdgeS004G003082P01LogP5 = N3.frac (816394579794725267623475510683025088582073396792862534693163423602957762872295005411349454400954320322265625) (1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049) := rfl
  have hBridge3 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hInt4 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge8 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge10 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge9.trans hBridge8
  have hInt11 : (1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (816394579794725267623475510683025088582073396792862534693163423602957762872295005411349454400954320322265625 : Int) * (3822786314178985892025 : Int) * (9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041 : Int) = (3120902026609179794569943430768623716860531509508563439857367600040029870870945011073158782257837828422080971756814548359619140625 : Int) * 1988110969907155578184759436957603250036020672998273049350646122224281536700694994517356268618694766625468419601828838081049 * 4567600631520697931700409 := rfl
  have hBridge15 : (q11EdgeS004G003082P01LogP5 * (q11EdgeS004G003082P01LogY ^ 2)) = N3.frac (3120902026609179794569943430768623716860531509508563439857367600040029870870945011073158782257837828422080971756814548359619140625) (9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3120902026609179794569943430768623716860531509508563439857367600040029870870945011073158782257837828422080971756814548359619140625 : Int) * 9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041 = (3120902026609179794569943430768623716860531509508563439857367600040029870870945011073158782257837828422080971756814548359619140625 : Int) * 9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041 := rfl
  have hBridge19 : (q11EdgeS004G003082P01LogP5 * (q11EdgeS004G003082P01LogY ^ 2)) = q11EdgeS004G003082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01LogY ^ 2) 5 q11EdgeS004G003082P01LogP5 q11EdgeS004G003082P01LogP6 q11EdgeS004G003082P01LogP5_exact hBridge19
def q11EdgeS004G003082P01LogPositive : QI := ⟨((1460611633941 : Rat) / 1099511627776), ((1460611633943 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P01LogPositive_exact : logPos q11EdgeS004G003082P01LogArgument q11EdgeS004G003082P01LogK = q11EdgeS004G003082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082P01LogArgument q11EdgeS004G003082P01LogK q11EdgeS004G003082P01LogDown q11EdgeS004G003082P01LogUp q11EdgeS004G003082P01LogY q11EdgeS004G003082P01LogH0 q11EdgeS004G003082P01LogP6 q11EdgeS004G003082P01LogPositive
    q11EdgeS004G003082P01LogDown_exact q11EdgeS004G003082P01LogUp_exact q11EdgeS004G003082P01LogY_exact q11EdgeS004G003082P01LogH0_exact q11EdgeS004G003082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P01LogDown = N3.frac (1037682942571) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082P01LogUp = N3.frac (259420735643) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G003082P01LogY = N3.frac (-61828685205) (2137194570347) := rfl
  have hBridge7 : q11EdgeS004G003082P01LogH0 = N3.frac (21875324775612487398094088841270728905474106082292652597081321054281830981145309550629355077252548496305583391342090653204964) (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539) := rfl
  have hBridge8 : q11EdgeS004G003082P01LogP6 = N3.frac (3120902026609179794569943430768623716860531509508563439857367600040029870870945011073158782257837828422080971756814548359619140625) (9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1037682942571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1037682942570 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2137194570347 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2137194570346 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-61828685205 : Int) * 1 < (0 : Int) * 2137194570347 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61828685204 rfl
  have hBridge16 : q11EdgeS004G003082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G003082P01LogY) = N3.frac (61828685205) (2137194570347) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-61828685205) (2137194570347))
  have hInt18 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-61828685205 : Int) * (21875324775612487398094088841270728905474106082292652597081321054281830981145309550629355077252548496305583391342090653204964 : Int) * (46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033 : Int) = (-1352522569308481744403788935938231109677452706240848242109366701250730045084249634568142404703616277262074020987166445463582543499357620 : Int) * 2137194570347 * 21869220668978711360032353806533635750396227402981003542857107344467096903707644939690918954805642432880152615620117218891539 := rfl
  have hBridge22 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogH0) = N3.frac (-1352522569308481744403788935938231109677452706240848242109366701250730045084249634568142404703616277262074020987166445463582543499357620) (46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1352522569308481744403788935938231109677452706240848242109366701250730045084249634568142404703616277262074020987166445463582543499357620 : Int) * (46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033 : Int) = (-2705045138616963488807577871876462219354905412481696484218733402501460090168499269136284809407232554524148041974332890927165086998715240 : Int) * 1 * 46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogH0)) = N3.frac (-2705045138616963488807577871876462219354905412481696484218733402501460090168499269136284809407232554524148041974332890927165086998715240) (46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19407643594897742634848228754408726055024765240377259388284981611859257270756657119589914813444326468351954814644194747948936485058677967499645071426558479187227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61828685205 : Int) * (3120902026609179794569943430768623716860531509508563439857367600040029870870945011073158782257837828422080971756814548359619140625 : Int) * (19407643594897742634848228754408726055024765240377259388284981611859257270756657119589914813444326468351954814644194747948936485058677967499645071426558479187227 : Int) = (192961268958865511081711600735650946980866853590388433174713131442841352284876458270507573573200994237449646273772582524091140979395751953125 : Int) * 2137194570347 * 9080896921681151100353427026808367231029536918208626216782212915053321228133737329038557289740796547509428873693246810362886071651752559261128449041 := rfl
  have hBridge32 : ((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) = N3.frac (192961268958865511081711600735650946980866853590388433174713131442841352284876458270507573573200994237449646273772582524091140979395751953125) (19407643594897742634848228754408726055024765240377259388284981611859257270756657119589914813444326468351954814644194747948936485058677967499645071426558479187227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2137194570347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-61828685205 : Int) * (-61828685205 : Int) * (4567600631520697931700409 : Int) = (3822786314178985892025 : Int) * 2137194570347 * 2137194570347 := rfl
  have hBridge37 : (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) = N3.frac (3822786314178985892025) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G003082P01LogY ^ 2) = (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogY) := pow_two q11EdgeS004G003082P01LogY
  have hBridge39 : (q11EdgeS004G003082P01LogY ^ 2) = N3.frac (3822786314178985892025) (4567600631520697931700409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4567600631520697931700409 - (3822786314178985892025 : Int) * 1) * (4567600631520697931700409 : Int) = (4563777845206518945808384 : Int) * 1 * 4567600631520697931700409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2)) = N3.frac (4563777845206518945808384) (4567600631520697931700409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19407643594897742634848228754408726055024765240377259388284981611859257270756657119589914813444326468351954814644194747948936485058677967499645071426558479187227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4567600631520697931700409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19391400652418698021847044300677873042266072505334890786551643417818603268419938344255044632651119089004103552930715564747868182459513058881504735474989402161152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4563777845206518945808384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (192961268958865511081711600735650946980866853590388433174713131442841352284876458270507573573200994237449646273772582524091140979395751953125 : Int) * 4567600631520697931700409 * (19391400652418698021847044300677873042266072505334890786551643417818603268419938344255044632651119089004103552930715564747868182459513058881504735474989402161152 : Int) = (192961268958865511081711600735650946980866853590388433174713131442841352284876458270507573573200994237449646273772582524091140979395751953125 : Int) * 19407643594897742634848228754408726055024765240377259388284981611859257270756657119589914813444326468351954814644194747948936485058677967499645071426558479187227 * (4563777845206518945808384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) / ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2))) = N3.frac (192961268958865511081711600735650946980866853590388433174713131442841352284876458270507573573200994237449646273772582524091140979395751953125) (19391400652418698021847044300677873042266072505334890786551643417818603268419938344255044632651119089004103552930715564747868182459513058881504735474989402161152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19391400652418698021847044300677873042266072505334890786551643417818603268419938344255044632651119089004103552930715564747868182459513058881504735474989402161152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (192961268958865511081711600735650946980866853590388433174713131442841352284876458270507573573200994237449646273772582524091140979395751953125 : Int) * (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) = (192961268958865511081711600735650946980866853590388433174713131442841352284876458270507573573200994237449646273772582524091140979395751953125 : Int) * 1 * 19391400652418698021847044300677873042266072505334890786551643417818603268419938344255044632651119089004103552930715564747868182459513058881504735474989402161152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) / ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2)))) = N3.frac (192961268958865511081711600735650946980866853590388433174713131442841352284876458270507573573200994237449646273772582524091140979395751953125) (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G003082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G003082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G003082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G003082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((259420735643 : Int) * 1099511627776 - (1037682942571 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G003082P01LogUp - q11EdgeS004G003082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1037682942571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1037682942571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1037682942571 : Int) = (1 : Int) * 1099511627776 * (1037682942571 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G003082P01LogUp - q11EdgeS004G003082P01LogDown) / q11EdgeS004G003082P01LogDown) = N3.frac (1) (1037682942571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2705045138616963488807577871876462219354905412481696484218733402501460090168499269136284809407232554524148041974332890927165086998715240 : Int) * 9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 - (192961268958865511081711600735650946980866853590388433174713131442841352284876458270507573573200994237449646273772582524091140979395751953125 : Int) * 46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033) * (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) = (-561146594268349772092288479319312900023209086726881336243746548271856471442087575216105559267096650467772825998675031431858799418258558936951645952513534706405 : Int) * 46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033 * 9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) / ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2))))) = N3.frac (-561146594268349772092288479319312900023209086726881336243746548271856471442087575216105559267096650467772825998675031431858799418258558936951645952513534706405) (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G003082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-561146594268349772092288479319312900023209086726881336243746548271856471442087575216105559267096650467772825998675031431858799418258558936951645952513534706405 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576) * (4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000 : Int) = (6141637847454049482045255757479694335180052701720548751785091789167515092679150086494597296474035311275752324794268190376153948941822685727290519442166156280315919689789822167 : Int) * 9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) / ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2))))) + ((q11EdgeS004G003082P01LogK : Rat) * L2.lo)) = N3.frac (6141637847454049482045255757479694335180052701720548751785091789167515092679150086494597296474035311275752324794268190376153948941822685727290519442166156280315919689789822167) (4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2705045138616963488807577871876462219354905412481696484218733402501460090168499269136284809407232554524148041974332890927165086998715240 : Int) * 9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 + (192961268958865511081711600735650946980866853590388433174713131442841352284876458270507573573200994237449646273772582524091140979395751953125 : Int) * 46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033) * (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) = (-561146594268349771706365941401581877859785885255579442282012841091079605092661312330422854697343733926757678852273042956959506870713393888769363993722030800155 : Int) * 46738779671461688936394074421573743618971864159523693493779380331873615294797874258181962262593443290230609555084024660598679244698594033 * 9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) / ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2))))) = N3.frac (-561146594268349771706365941401581877859785885255579442282012841091079605092661312330422854697343733926757678852273042956959506870713393888769363993722030800155) (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1037682942571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-561146594268349771706365941401581877859785885255579442282012841091079605092661312330422854697343733926757678852273042956959506870713393888769363993722030800155 : Int) * 1037682942571 + (1 : Int) * 9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576) * (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) = (-561146594259006165939669094111458819878864897528648924558815922842682320183766229085206632728158603415167511436391915191444755035980997571130408113045225225499 : Int) * 9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 * 1037682942571 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) / ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2))))) + ((q11EdgeS004G003082P01LogUp - q11EdgeS004G003082P01LogDown) / q11EdgeS004G003082P01LogDown)) = N3.frac (-561146594259006165939669094111458819878864897528648924558815922842682320183766229085206632728158603415167511436391915191444755035980997571130408113045225225499) (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G003082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-561146594259006165939669094111458819878864897528648924558815922842682320183766229085206632728158603415167511436391915191444755035980997571130408113045225225499 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576) * (4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000 : Int) = (6141637847458504860659686559758343082703451689251691122355845219502802683681076980467336291934239428763116311379377059609007908948159029936279236531784754522020624325159594793 : Int) * 9695700326209349010923522150338936521133036252667445393275821708909301634209969172127522316325559544502051776465357782373934091229756529440752367737494701080576 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) / ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2))))) + ((q11EdgeS004G003082P01LogUp - q11EdgeS004G003082P01LogDown) / q11EdgeS004G003082P01LogDown)) + ((q11EdgeS004G003082P01LogK : Rat) * L2.hi)) = N3.frac (6141637847458504860659686559758343082703451689251691122355845219502802683681076980467336291934239428763116311379377059609007908948159029936279236531784754522020624325159594793) (4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1460611633941 : Int) * 4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000 ≤ (6141637847454049482045255757479694335180052701720548751785091789167515092679150086494597296474035311275752324794268190376153948941822685727290519442166156280315919689789822167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3450081164557951367424234778411084703227314365043713623726839327582274440358589489417271547391458485783780103711250870359348776622031102461570697769040797647296338155737710592 rfl
  have hInt115 : (6141637847454049482045255757479694335180052701720548751785091789167515092679150086494597296474035311275752324794268190376153948941822685727290519442166156280315919689789822167 : Int) * 1099511627776 < ((1460611633941 : Int)+1) * 4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1173189025780826656735922496950422961039766062444348945546070651717891515285049680336528995595201300679982073024320887135546248263984088349945285687329890352703661844262289407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) / ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2))))) + ((q11EdgeS004G003082P01LogK : Rat) * L2.lo))) = N3.frac (1460611633941) 1099511627776 := root129_rdn_cert (1460611633941 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1460611633943 : Int)-1) * 4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000 < (6141637847458504860659686559758343082703451689251691122355845219502802683681076980467336291934239428763116311379377059609007908948159029936279236531784754522020624325159594793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3725551566930364240374771822245646467636909296608153421141805983904478429232966587303574452153922700913698299365661057518930847110231369674548938052781392400007581836003770367 rfl
  have hInt119 : (6141637847458504860659686559758343082703451689251691122355845219502802683681076980467336291934239428763116311379377059609007908948159029936279236531784754522020624325159594793 : Int) * 1099511627776 ≤ (1460611633943 : Int) * 4623270190338778024160157275361507664267080427488062569272909979300165955643639169753800542986659786463762176735571757494895024886015190811515983456370688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 897718623408413783785385453115861196630171130879909148131103995395687526410672582450226090832737085550063877369910699975964177775783821136967045403589295599992418163996229632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) / ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2))))) + ((q11EdgeS004G003082P01LogUp - q11EdgeS004G003082P01LogDown) / q11EdgeS004G003082P01LogDown)) + ((q11EdgeS004G003082P01LogK : Rat) * L2.hi))) = N3.frac (1460611633943) 1099511627776 := root129_rup_cert (1460611633943 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G003082P01LogPositive.lo = N3.frac (1460611633941) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G003082P01LogPositive.hi = N3.frac (1460611633943) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1460611633941 : Int) * 1099511627776 = (1460611633941 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) / ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2))))) + ((q11EdgeS004G003082P01LogK : Rat) * L2.lo))) = q11EdgeS004G003082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1460611633943 : Int) * 1099511627776 = (1460611633943 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G003082P01LogY * q11EdgeS004G003082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P01LogY) * q11EdgeS004G003082P01LogP6) / ((1 : Rat) - (q11EdgeS004G003082P01LogY ^ 2))))) + ((q11EdgeS004G003082P01LogUp - q11EdgeS004G003082P01LogDown) / q11EdgeS004G003082P01LogDown)) + ((q11EdgeS004G003082P01LogK : Rat) * L2.hi))) = q11EdgeS004G003082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G003082P01LogValue : QI := ⟨((1460611633941 : Rat) / 1099511627776), ((1460611633943 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P01LogValue_exact : logI q11EdgeS004G003082P01LogArgument = q11EdgeS004G003082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082P01LogArgument q11EdgeS004G003082P01LogK q11EdgeS004G003082P01LogPositive q11EdgeS004G003082P01LogValue q11EdgeS004G003082P01LogK_exact q11EdgeS004G003082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P01LogArgument = N3.frac (43606797596783265518394879401228856531889) (11551259792546497113127612072885506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11551259792546497113127612072885506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11551259792546497113127612072885506249999 rfl
  have hInt7 : (0 : Int) * 11551259792546497113127612072885506250000 < (43606797596783265518394879401228856531889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43606797596783265518394879401228856531888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P01LogPositive.lo = N3.frac (1460611633941) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G003082P01LogPositive.hi = N3.frac (1460611633943) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G003082P01LogValue.lo = N3.frac (1460611633941) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G003082P01LogValue.hi = N3.frac (1460611633943) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1460611633941 : Int) * 1099511627776 = (1460611633941 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G003082P01LogPositive.lo = q11EdgeS004G003082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1460611633943 : Int) * 1099511627776 = (1460611633943 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G003082P01LogPositive.hi = q11EdgeS004G003082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082P01AtanMagnitude : Rat := ((199213191348602756167 : Rat) / 62617106205000000000)
def q11EdgeS004G003082P01AtanReduced : Rat := ((62617106205000000000 : Rat) / 199213191348602756167)
def q11EdgeS004G003082P01AtanRatio : Rat := ((51255233471397243833 : Rat) / 859469871599411024668)
def q11EdgeS004G003082P01AtanDown : Rat := ((16392583105 : Rat) / 274877906944)
def q11EdgeS004G003082P01AtanUp : Rat := ((65570332421 : Rat) / 1099511627776)
def q11EdgeS004G003082P01AtanIndex : Nat := 1
theorem q11EdgeS004G003082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082P01AtanArgument = q11EdgeS004G003082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082P01AtanArgument = N3.frac (199213191348602756167) (62617106205000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (62617106205000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62617106204999999999 rfl
  have hInt5 : (0 : Int) * 62617106205000000000 ≤ (199213191348602756167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199213191348602756167 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082P01AtanMagnitude = N3.frac (199213191348602756167) (62617106205000000000) := rfl
  have hInt8 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199213191348602756167 : Int) * 62617106205000000000 = (199213191348602756167 : Int) * 62617106205000000000 := rfl
  have hBridge11 : q11EdgeS004G003082P01AtanArgument = q11EdgeS004G003082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082P01AtanMagnitude = q11EdgeS004G003082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G003082P01AtanMagnitude = N3.frac (199213191348602756167) (62617106205000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (62617106205000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62617106204999999999 rfl
  have hInt5 : (1 : Int) * 62617106205000000000 < (199213191348602756167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136596085143602756166 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (62617106205000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199213191348602756167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199213191348602756167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 62617106205000000000 * (199213191348602756167 : Int) = (62617106205000000000 : Int) * 1 * (199213191348602756167 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082P01AtanMagnitude) = N3.frac (62617106205000000000) (199213191348602756167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082P01AtanReduced = N3.frac (62617106205000000000) (199213191348602756167) := rfl
  have hInt14 : (199213191348602756167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199213191348602756167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (62617106205000000000 : Int) * 199213191348602756167 = (62617106205000000000 : Int) * 199213191348602756167 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082P01AtanMagnitude) = q11EdgeS004G003082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082P01AtanIndex_exact : atIdx q11EdgeS004G003082P01AtanReduced = q11EdgeS004G003082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G003082P01AtanReduced = N3.frac (62617106205000000000) (199213191348602756167) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (199213191348602756167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199213191348602756166 rfl
  have hInt12 : (1 : Int) * 199213191348602756167 ≤ (62617106205000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301723658291397243833 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (199213191348602756167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199213191348602756166 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (62617106205000000000 : Int) * 8 < (3 : Int) * 199213191348602756167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96702724405808268500 rfl
  have hBridge25 : q11EdgeS004G003082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G003082P01AtanIndex]
theorem q11EdgeS004G003082P01AtanRatio_exact : (q11EdgeS004G003082P01AtanReduced - (q11EdgeS004G003082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082P01AtanReduced * ((q11EdgeS004G003082P01AtanIndex : Rat) / 4)) = q11EdgeS004G003082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G003082P01AtanReduced = N3.frac (62617106205000000000) (199213191348602756167) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G003082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G003082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G003082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199213191348602756167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (796852765394411024668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((62617106205000000000 : Int) * 4 - (1 : Int) * 199213191348602756167) * (796852765394411024668 : Int) = (51255233471397243833 : Int) * 199213191348602756167 * 4 := rfl
  have hBridge16 : (q11EdgeS004G003082P01AtanReduced - ((q11EdgeS004G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (51255233471397243833) (796852765394411024668) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199213191348602756167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199213191348602756167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62617106205000000000 : Int) * (1 : Int) * (199213191348602756167 : Int) = (15654276551250000000 : Int) * 199213191348602756167 * 4 := rfl
  have hBridge22 : (q11EdgeS004G003082P01AtanReduced * ((q11EdgeS004G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (15654276551250000000) (199213191348602756167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (199213191348602756167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199213191348602756167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 199213191348602756167 + (15654276551250000000 : Int) * 1) * (199213191348602756167 : Int) = (214867467899852756167 : Int) * 1 * 199213191348602756167 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082P01AtanReduced * ((q11EdgeS004G003082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (214867467899852756167) (199213191348602756167) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (796852765394411024668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (199213191348602756167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (859469871599411024668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214867467899852756167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (51255233471397243833 : Int) * 199213191348602756167 * (859469871599411024668 : Int) = (51255233471397243833 : Int) * 796852765394411024668 * (214867467899852756167 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P01AtanReduced - ((q11EdgeS004G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P01AtanReduced * ((q11EdgeS004G003082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51255233471397243833) (859469871599411024668) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082P01AtanRatio = N3.frac (51255233471397243833) (859469871599411024668) := rfl
  have hInt35 : (859469871599411024668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (859469871599411024668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (51255233471397243833 : Int) * 859469871599411024668 = (51255233471397243833 : Int) * 859469871599411024668 := rfl
  have hBridge38 : ((q11EdgeS004G003082P01AtanReduced - ((q11EdgeS004G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P01AtanReduced * ((q11EdgeS004G003082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082P01AtanDown_exact : rdn q11EdgeS004G003082P01AtanRatio = q11EdgeS004G003082P01AtanDown := by
  have hBridge1 : q11EdgeS004G003082P01AtanRatio = N3.frac (51255233471397243833) (859469871599411024668) := rfl
  have hInt2 : 0 < (859469871599411024668 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65570332420 : Int) * 859469871599411024668 ≤ (51255233471397243833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 426804740248227368848 rfl
  have hInt4 : (51255233471397243833 : Int) * 1099511627776 < ((65570332420 : Int)+1) * 859469871599411024668 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432665131351183655819 rfl
  have hBridge5 : (rdn q11EdgeS004G003082P01AtanRatio) = N3.frac (65570332420) 1099511627776 := root129_rdn_cert (65570332420 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65570332420 : Int) * 274877906944 = (16392583105 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082P01AtanRatio) = q11EdgeS004G003082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082P01AtanUp_exact : rup q11EdgeS004G003082P01AtanRatio = q11EdgeS004G003082P01AtanUp := by
  have hBridge1 : q11EdgeS004G003082P01AtanRatio = N3.frac (51255233471397243833) (859469871599411024668) := rfl
  have hInt2 : 0 < (859469871599411024668 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65570332421 : Int)-1) * 859469871599411024668 < (51255233471397243833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426804740248227368847 rfl
  have hInt4 : (51255233471397243833 : Int) * 1099511627776 ≤ (65570332421 : Int) * 859469871599411024668 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 432665131351183655820 rfl
  have hBridge5 : (rup q11EdgeS004G003082P01AtanRatio) = N3.frac (65570332421) 1099511627776 := root129_rup_cert (65570332421 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P01AtanUp = N3.frac (65570332421) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65570332421 : Int) * 1099511627776 = (65570332421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082P01AtanRatio) = q11EdgeS004G003082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082P01AtanH0 : Rat := ((1704580561809752800120753479919575490987117726304054069909761350116744454768050711140843025073738840246751160538832193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS004G003082P01AtanH1 : Rat := ((7512860064654720095361379106123069484283908487129511479411612280551914626097111096676073210431 : Rat) / (693 * 2 ^ 304))
def q11EdgeS004G003082P01AtanH2 : Rat := ((298174602765642173057271537424755433541533774903105587958206125428152133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G003082P01AtanH3 : Rat := ((563631253185217151153761153475076122726494863679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G003082P01AtanH4 : Rat := ((828718049957368574641271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G003082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P01AtanP1 : Rat := ((268716780854331441025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G003082P01AtanP2 : Rat := ((72208708312714788499878010123853053050625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G003082P01AtanP3 : Rat := ((19403691647442120851423770862218072034754044525586228526890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G003082P01AtanP4 : Rat := ((5214097556190725797929437483832134058645327146140835683081287262460930618812890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G003082P01AtanP5 : Rat := ((1401115510360008381107882788552372411597460702280998991411754908148092510841031634575149322501962890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G003082P01AtanP6 : Rat := ((376503249549015125952667372320189264536047992176001728165948805876127352457593501612999785026107545995896602238730712890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G003082P01AtanH6_exact : hsum (-q11EdgeS004G003082P01AtanDown ^ 2) 6 0 = q11EdgeS004G003082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge8 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (-268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082P01AtanH5_exact : hsum (-q11EdgeS004G003082P01AtanDown ^ 2) 5 1 = q11EdgeS004G003082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge8 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (-268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-268716780854331441025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH6)) = q11EdgeS004G003082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P01AtanDown ^ 2) 5 0 q11EdgeS004G003082P01AtanH6 q11EdgeS004G003082P01AtanH5 q11EdgeS004G003082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bf5623978fa07ca8 : q11EdgeS004G003082P01AtanH4 = N3.frac (828718049957368574641271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanH4_exact : hsum (-q11EdgeS004G003082P01AtanDown ^ 2) 4 2 = q11EdgeS004G003082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge8 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (-268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P01AtanH4 = N3.frac (828718049957368574641271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bf5623978fa07ca8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-268716780854331441025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-268716780854331441025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH5) = N3.frac (-268716780854331441025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-268716780854331441025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828718049957368574641271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH5)) = N3.frac (828718049957368574641271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828718049957368574641271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828718049957368574641271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH5)) = q11EdgeS004G003082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P01AtanDown ^ 2) 4 1 q11EdgeS004G003082P01AtanH5 q11EdgeS004G003082P01AtanH4 q11EdgeS004G003082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_659909ca5ac7d534 : q11EdgeS004G003082P01AtanH3 = N3.frac (563631253185217151153761153475076122726494863679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanH3_exact : hsum (-q11EdgeS004G003082P01AtanDown ^ 2) 3 3 = q11EdgeS004G003082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge8 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (-268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P01AtanH3 = N3.frac (563631253185217151153761153475076122726494863679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_659909ca5ac7d534
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P01AtanH4 = N3.frac (828718049957368574641271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bf5623978fa07ca8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-268716780854331441025 : Int) * (828718049957368574641271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-222690446620423106474298632417707325867542775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH4) = N3.frac (-222690446620423106474298632417707325867542775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-222690446620423106474298632417707325867542775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563631253185217151153761153475076122726494863679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH4)) = N3.frac (563631253185217151153761153475076122726494863679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563631253185217151153761153475076122726494863679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563631253185217151153761153475076122726494863679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH4)) = q11EdgeS004G003082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P01AtanDown ^ 2) 3 2 q11EdgeS004G003082P01AtanH4 q11EdgeS004G003082P01AtanH3 q11EdgeS004G003082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a63e2b58fe29e7d : q11EdgeS004G003082P01AtanH2 = N3.frac (298174602765642173057271537424755433541533774903105587958206125428152133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanH2_exact : hsum (-q11EdgeS004G003082P01AtanDown ^ 2) 2 4 = q11EdgeS004G003082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge8 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (-268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P01AtanH2 = N3.frac (298174602765642173057271537424755433541533774903105587958206125428152133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5a63e2b58fe29e7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P01AtanH3 = N3.frac (563631253185217151153761153475076122726494863679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_659909ca5ac7d534
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-268716780854331441025 : Int) * (563631253185217151153761153475076122726494863679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-151457175944824197199265172023646273550976490804855942454141003030975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH3) = N3.frac (-151457175944824197199265172023646273550976490804855942454141003030975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-151457175944824197199265172023646273550976490804855942454141003030975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298174602765642173057271537424755433541533774903105587958206125428152133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH3)) = N3.frac (298174602765642173057271537424755433541533774903105587958206125428152133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298174602765642173057271537424755433541533774903105587958206125428152133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298174602765642173057271537424755433541533774903105587958206125428152133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH3)) = q11EdgeS004G003082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P01AtanDown ^ 2) 2 3 q11EdgeS004G003082P01AtanH3 q11EdgeS004G003082P01AtanH2 q11EdgeS004G003082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a35a84a3973bcd9a : q11EdgeS004G003082P01AtanH1 = N3.frac (7512860064654720095361379106123069484283908487129511479411612280551914626097111096676073210431) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanH1_exact : hsum (-q11EdgeS004G003082P01AtanDown ^ 2) 1 5 = q11EdgeS004G003082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge8 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (-268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P01AtanH1 = N3.frac (7512860064654720095361379106123069484283908487129511479411612280551914626097111096676073210431) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a35a84a3973bcd9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P01AtanH2 = N3.frac (298174602765642173057271537424755433541533774903105587958206125428152133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5a63e2b58fe29e7d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-268716780854331441025 : Int) * (298174602765642173057271537424755433541533774903105587958206125428152133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-16024903877540479486796158237992198962318695859788902939562820261878657828181369377763491265 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH2) = N3.frac (-16024903877540479486796158237992198962318695859788902939562820261878657828181369377763491265) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-16024903877540479486796158237992198962318695859788902939562820261878657828181369377763491265 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7512860064654720095361379106123069484283908487129511479411612280551914626097111096676073210431 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH2)) = N3.frac (7512860064654720095361379106123069484283908487129511479411612280551914626097111096676073210431) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7512860064654720095361379106123069484283908487129511479411612280551914626097111096676073210431 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7512860064654720095361379106123069484283908487129511479411612280551914626097111096676073210431 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH2)) = q11EdgeS004G003082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P01AtanDown ^ 2) 1 4 q11EdgeS004G003082P01AtanH2 q11EdgeS004G003082P01AtanH1 q11EdgeS004G003082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0e11a939780a938a : q11EdgeS004G003082P01AtanH0 = N3.frac (1704580561809752800120753479919575490987117726304054069909761350116744454768050711140843025073738840246751160538832193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanH0_exact : hsum (-q11EdgeS004G003082P01AtanDown ^ 2) 0 6 = q11EdgeS004G003082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge8 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (-268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P01AtanH0 = N3.frac (1704580561809752800120753479919575490987117726304054069909761350116744454768050711140843025073738840246751160538832193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0e11a939780a938a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P01AtanH1 = N3.frac (7512860064654720095361379106123069484283908487129511479411612280551914626097111096676073210431) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a35a84a3973bcd9a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-268716780854331441025 : Int) * (7512860064654720095361379106123069484283908487129511479411612280551914626097111096676073210431 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-2018831571583080761082444417894781945398480847980588895749107954648369459922223466037382090964068445685914291331775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH1) = N3.frac (-2018831571583080761082444417894781945398480847980588895749107954648369459922223466037382090964068445685914291331775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-2018831571583080761082444417894781945398480847980588895749107954648369459922223466037382090964068445685914291331775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1704580561809752800120753479919575490987117726304054069909761350116744454768050711140843025073738840246751160538832193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH1)) = N3.frac (1704580561809752800120753479919575490987117726304054069909761350116744454768050711140843025073738840246751160538832193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1704580561809752800120753479919575490987117726304054069909761350116744454768050711140843025073738840246751160538832193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1704580561809752800120753479919575490987117726304054069909761350116744454768050711140843025073738840246751160538832193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P01AtanDown ^ 2)) * q11EdgeS004G003082P01AtanH1)) = q11EdgeS004G003082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P01AtanDown ^ 2) 0 5 q11EdgeS004G003082P01AtanH1 q11EdgeS004G003082P01AtanH0 q11EdgeS004G003082P01AtanH1_exact hBridge33
theorem q11EdgeS004G003082P01AtanP0_exact : (q11EdgeS004G003082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G003082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_219012e0f7ad473f : q11EdgeS004G003082P01AtanP1 = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanP1_exact : (q11EdgeS004G003082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G003082P01AtanP1 = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_219012e0f7ad473f
  have hBridge2 : q11EdgeS004G003082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge10 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (268716780854331441025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P01AtanP0 * (q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (268716780854331441025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (268716780854331441025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P01AtanP0 * (q11EdgeS004G003082P01AtanDown ^ 2)) = q11EdgeS004G003082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01AtanDown ^ 2) 0 q11EdgeS004G003082P01AtanP0 q11EdgeS004G003082P01AtanP1 q11EdgeS004G003082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fc87fe0c1f479a33 : q11EdgeS004G003082P01AtanP2 = N3.frac (72208708312714788499878010123853053050625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanP2_exact : (q11EdgeS004G003082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G003082P01AtanP2 = N3.frac (72208708312714788499878010123853053050625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fc87fe0c1f479a33
  have hBridge2 : q11EdgeS004G003082P01AtanP1 = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_219012e0f7ad473f
  have hBridge3 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge10 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (268716780854331441025 : Int) * (268716780854331441025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (72208708312714788499878010123853053050625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P01AtanP1 * (q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (72208708312714788499878010123853053050625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72208708312714788499878010123853053050625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (72208708312714788499878010123853053050625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P01AtanP1 * (q11EdgeS004G003082P01AtanDown ^ 2)) = q11EdgeS004G003082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01AtanDown ^ 2) 1 q11EdgeS004G003082P01AtanP1 q11EdgeS004G003082P01AtanP2 q11EdgeS004G003082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_91d22e5e97b16d66 : q11EdgeS004G003082P01AtanP3 = N3.frac (19403691647442120851423770862218072034754044525586228526890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanP3_exact : (q11EdgeS004G003082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G003082P01AtanP3 = N3.frac (19403691647442120851423770862218072034754044525586228526890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_91d22e5e97b16d66
  have hBridge2 : q11EdgeS004G003082P01AtanP2 = N3.frac (72208708312714788499878010123853053050625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fc87fe0c1f479a33
  have hBridge3 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge10 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72208708312714788499878010123853053050625 : Int) * (268716780854331441025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (19403691647442120851423770862218072034754044525586228526890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P01AtanP2 * (q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (19403691647442120851423770862218072034754044525586228526890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19403691647442120851423770862218072034754044525586228526890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (19403691647442120851423770862218072034754044525586228526890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P01AtanP2 * (q11EdgeS004G003082P01AtanDown ^ 2)) = q11EdgeS004G003082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01AtanDown ^ 2) 2 q11EdgeS004G003082P01AtanP2 q11EdgeS004G003082P01AtanP3 q11EdgeS004G003082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c08429354d9663fa : q11EdgeS004G003082P01AtanP4 = N3.frac (5214097556190725797929437483832134058645327146140835683081287262460930618812890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanP4_exact : (q11EdgeS004G003082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G003082P01AtanP4 = N3.frac (5214097556190725797929437483832134058645327146140835683081287262460930618812890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c08429354d9663fa
  have hBridge2 : q11EdgeS004G003082P01AtanP3 = N3.frac (19403691647442120851423770862218072034754044525586228526890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_91d22e5e97b16d66
  have hBridge3 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge10 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19403691647442120851423770862218072034754044525586228526890625 : Int) * (268716780854331441025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5214097556190725797929437483832134058645327146140835683081287262460930618812890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P01AtanP3 * (q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (5214097556190725797929437483832134058645327146140835683081287262460930618812890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5214097556190725797929437483832134058645327146140835683081287262460930618812890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5214097556190725797929437483832134058645327146140835683081287262460930618812890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P01AtanP3 * (q11EdgeS004G003082P01AtanDown ^ 2)) = q11EdgeS004G003082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01AtanDown ^ 2) 3 q11EdgeS004G003082P01AtanP3 q11EdgeS004G003082P01AtanP4 q11EdgeS004G003082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c80e5e4c46d93302 : q11EdgeS004G003082P01AtanP5 = N3.frac (1401115510360008381107882788552372411597460702280998991411754908148092510841031634575149322501962890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanP5_exact : (q11EdgeS004G003082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G003082P01AtanP5 = N3.frac (1401115510360008381107882788552372411597460702280998991411754908148092510841031634575149322501962890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c80e5e4c46d93302
  have hBridge2 : q11EdgeS004G003082P01AtanP4 = N3.frac (5214097556190725797929437483832134058645327146140835683081287262460930618812890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c08429354d9663fa
  have hBridge3 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge10 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5214097556190725797929437483832134058645327146140835683081287262460930618812890625 : Int) * (268716780854331441025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1401115510360008381107882788552372411597460702280998991411754908148092510841031634575149322501962890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P01AtanP4 * (q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (1401115510360008381107882788552372411597460702280998991411754908148092510841031634575149322501962890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1401115510360008381107882788552372411597460702280998991411754908148092510841031634575149322501962890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1401115510360008381107882788552372411597460702280998991411754908148092510841031634575149322501962890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P01AtanP4 * (q11EdgeS004G003082P01AtanDown ^ 2)) = q11EdgeS004G003082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01AtanDown ^ 2) 4 q11EdgeS004G003082P01AtanP4 q11EdgeS004G003082P01AtanP5 q11EdgeS004G003082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cce1ecb636a81f03 : q11EdgeS004G003082P01AtanP6 = N3.frac (376503249549015125952667372320189264536047992176001728165948805876127352457593501612999785026107545995896602238730712890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanP6_exact : (q11EdgeS004G003082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G003082P01AtanP6 = N3.frac (376503249549015125952667372320189264536047992176001728165948805876127352457593501612999785026107545995896602238730712890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cce1ecb636a81f03
  have hBridge2 : q11EdgeS004G003082P01AtanP5 = N3.frac (1401115510360008381107882788552372411597460702280998991411754908148092510841031634575149322501962890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c80e5e4c46d93302
  have hBridge3 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16392583105 : Int) * (16392583105 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (268716780854331441025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P01AtanDown ^ 2) = (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanDown) := pow_two q11EdgeS004G003082P01AtanDown
  have hBridge10 : (q11EdgeS004G003082P01AtanDown ^ 2) = N3.frac (268716780854331441025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1401115510360008381107882788552372411597460702280998991411754908148092510841031634575149322501962890625 : Int) * (268716780854331441025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (376503249549015125952667372320189264536047992176001728165948805876127352457593501612999785026107545995896602238730712890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P01AtanP5 * (q11EdgeS004G003082P01AtanDown ^ 2)) = N3.frac (376503249549015125952667372320189264536047992176001728165948805876127352457593501612999785026107545995896602238730712890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (376503249549015125952667372320189264536047992176001728165948805876127352457593501612999785026107545995896602238730712890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (376503249549015125952667372320189264536047992176001728165948805876127352457593501612999785026107545995896602238730712890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P01AtanP5 * (q11EdgeS004G003082P01AtanDown ^ 2)) = q11EdgeS004G003082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P01AtanDown ^ 2) 5 q11EdgeS004G003082P01AtanP5 q11EdgeS004G003082P01AtanP6 q11EdgeS004G003082P01AtanP5_exact hBridge19
def q11EdgeS004G003082P01AtanSeries : QI := ⟨((27446561792978027772685997506769488066393708978320304949849695751007293142255671111681906458803583641673941985805992770019197516184365225339997681152395 : Rat) / (9009 * 2 ^ 494)), ((27446561793397114091184540588505788180713628373141144966119775147640541834672401048768102544315569982614307728599878755485079127126424306603229621456501 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS004G003082P01AtanShifted : QI := ⟨((66913625952419591902251202907089825341507031287809852701589712787661622485488058114570991020717032404670497235080973031358939021226185810332491973638518607154537309191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((66913625952619427831845292811548615550877677863096639276951236846317509267386054926466605050306227596158689972647927257952322418201152921683765336781027970835875093497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G003082P01AtanPositive : QI := ⟨((278217726270247836468336701445803117551465297484123164024856737830062307774140704528269597125607335051641112241227323177075593051500913490990181460748057667441132839943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((278217726270447672399029378564707094245699881928285209789612368164783379130182847631152124201877282917803673638266894558675963980603722487718997433769266568713266256889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G003082P01AtanValue : QI := ⟨((696129585947 : Rat) / 549755813888), ((174032396487 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2f6faaf034ec7e25 : q11EdgeS004G003082P01AtanSeries.lo = N3.frac (27446561792978027772685997506769488066393708978320304949849695751007293142255671111681906458803583641673941985805992770019197516184365225339997681152395) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54bab84e20c12082 : q11EdgeS004G003082P01AtanSeries.hi = N3.frac (27446561793397114091184540588505788180713628373141144966119775147640541834672401048768102544315569982614307728599878755485079127126424306603229621456501) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanSeries_exact : atser q11EdgeS004G003082P01AtanRatio = q11EdgeS004G003082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082P01AtanRatio q11EdgeS004G003082P01AtanDown q11EdgeS004G003082P01AtanUp q11EdgeS004G003082P01AtanH0 q11EdgeS004G003082P01AtanP6 q11EdgeS004G003082P01AtanSeries
    q11EdgeS004G003082P01AtanDown_exact q11EdgeS004G003082P01AtanUp_exact q11EdgeS004G003082P01AtanH0_exact q11EdgeS004G003082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P01AtanDown = N3.frac (16392583105) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G003082P01AtanUp = N3.frac (65570332421) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082P01AtanH0 = N3.frac (1704580561809752800120753479919575490987117726304054069909761350116744454768050711140843025073738840246751160538832193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0e11a939780a938a
  have hBridge7 : q11EdgeS004G003082P01AtanP6 = N3.frac (376503249549015125952667372320189264536047992176001728165948805876127352457593501612999785026107545995896602238730712890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cce1ecb636a81f03
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16392583105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16392583105 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G003082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (16392583105 : Int) * (1704580561809752800120753479919575490987117726304054069909761350116744454768050711140843025073738840246751160538832193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (27942478518633961975485905454799589952327505812857850839409242782505734926833184781230618648280862691811187105388003303401899265 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanH0) = N3.frac (27942478518633961975485905454799589952327505812857850839409242782505734926833184781230618648280862691811187105388003303401899265) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16392583105 : Int) * (376503249549015125952667372320189264536047992176001728165948805876127352457593501612999785026107545995896602238730712890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6171860807534784223081142197180679188235995980013498115583935031499929960724727463499050524387602542405345041185522260775465087890625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanP6) = N3.frac (6171860807534784223081142197180679188235995980013498115583935031499929960724727463499050524387602542405345041185522260775465087890625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6171860807534784223081142197180679188235995980013498115583935031499929960724727463499050524387602542405345041185522260775465087890625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6171860807534784223081142197180679188235995980013498115583935031499929960724727463499050524387602542405345041185522260775465087890625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanP6) / (13 : Rat)) = N3.frac (6171860807534784223081142197180679188235995980013498115583935031499929960724727463499050524387602542405345041185522260775465087890625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((27942478518633961975485905454799589952327505812857850839409242782505734926833184781230618648280862691811187105388003303401899265 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6171860807534784223081142197180679188235995980013498115583935031499929960724727463499050524387602542405345041185522260775465087890625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (27446561792978027772685997506769488066393708978320304949849695751007293142255671111681906458803583641673941985805992770019197516184365225339997681152395 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanH0) - ((q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanP6) / (13 : Rat))) = N3.frac (27446561792978027772685997506769488066393708978320304949849695751007293142255671111681906458803583641673941985805992770019197516184365225339997681152395) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((27942478518633961975485905454799589952327505812857850839409242782505734926833184781230618648280862691811187105388003303401899265 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6171860807534784223081142197180679188235995980013498115583935031499929960724727463499050524387602542405345041185522260775465087890625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (27446561792978036326885076749980421256856794270741659844940124049715681341589624770584832023275848051357968787023116543827424599318218660134609497558645 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanH0) + ((q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanP6) / (13 : Rat))) = N3.frac (27446561792978036326885076749980421256856794270741659844940124049715681341589624770584832023275848051357968787023116543827424599318218660134609497558645) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65570332421 : Int) * 274877906944 - (16392583105 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G003082P01AtanUp - q11EdgeS004G003082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((27446561792978036326885076749980421256856794270741659844940124049715681341589624770584832023275848051357968787023116543827424599318218660134609497558645 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (27446561793397114091184540588505788180713628373141144966119775147640541834672401048768102544315569982614307728599878755485079127126424306603229621456501 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanH0) + ((q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P01AtanUp - q11EdgeS004G003082P01AtanDown)) = N3.frac (27446561793397114091184540588505788180713628373141144966119775147640541834672401048768102544315569982614307728599878755485079127126424306603229621456501) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G003082P01AtanSeries.lo = N3.frac (27446561792978027772685997506769488066393708978320304949849695751007293142255671111681906458803583641673941985805992770019197516184365225339997681152395) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2f6faaf034ec7e25
  have hBridge52 : q11EdgeS004G003082P01AtanSeries.hi = N3.frac (27446561793397114091184540588505788180713628373141144966119775147640541834672401048768102544315569982614307728599878755485079127126424306603229621456501) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54bab84e20c12082
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (27446561792978027772685997506769488066393708978320304949849695751007293142255671111681906458803583641673941985805992770019197516184365225339997681152395 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (27446561792978027772685997506769488066393708978320304949849695751007293142255671111681906458803583641673941985805992770019197516184365225339997681152395 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanH0) - ((q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanP6) / (13 : Rat))) = q11EdgeS004G003082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (27446561793397114091184540588505788180713628373141144966119775147640541834672401048768102544315569982614307728599878755485079127126424306603229621456501 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (27446561793397114091184540588505788180713628373141144966119775147640541834672401048768102544315569982614307728599878755485079127126424306603229621456501 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanH0) + ((q11EdgeS004G003082P01AtanDown * q11EdgeS004G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P01AtanUp - q11EdgeS004G003082P01AtanDown)) = q11EdgeS004G003082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c06671b495e7b7ef : q11EdgeS004G003082P01AtanShifted.lo = N3.frac (66913625952419591902251202907089825341507031287809852701589712787661622485488058114570991020717032404670497235080973031358939021226185810332491973638518607154537309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c450b955662bcd8 : q11EdgeS004G003082P01AtanShifted.hi = N3.frac (66913625952619427831845292811548615550877677863096639276951236846317509267386054926466605050306227596158689972647927257952322418201152921683765336781027970835875093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanShifted_exact : atanS q11EdgeS004G003082P01AtanReduced = q11EdgeS004G003082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082P01AtanReduced q11EdgeS004G003082P01AtanRatio q11EdgeS004G003082P01AtanIndex q11EdgeS004G003082P01AtanSeries q11EdgeS004G003082P01AtanShifted
    q11EdgeS004G003082P01AtanIndex_exact q11EdgeS004G003082P01AtanRatio_exact q11EdgeS004G003082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082P01AtanSeries.lo = N3.frac (27446561792978027772685997506769488066393708978320304949849695751007293142255671111681906458803583641673941985805992770019197516184365225339997681152395) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2f6faaf034ec7e25
  have hBridge9 : q11EdgeS004G003082P01AtanSeries.hi = N3.frac (27446561793397114091184540588505788180713628373141144966119775147640541834672401048768102544315569982614307728599878755485079127126424306603229621456501) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54bab84e20c12082
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (27446561792978027772685997506769488066393708978320304949849695751007293142255671111681906458803583641673941985805992770019197516184365225339997681152395 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (66913625952419591902251202907089825341507031287809852701589712787661622485488058114570991020717032404670497235080973031358939021226185810332491973638518607154537309191 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G003082P01AtanSeries.lo) = N3.frac (66913625952419591902251202907089825341507031287809852701589712787661622485488058114570991020717032404670497235080973031358939021226185810332491973638518607154537309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (27446561793397114091184540588505788180713628373141144966119775147640541834672401048768102544315569982614307728599878755485079127126424306603229621456501 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (66913625952619427831845292811548615550877677863096639276951236846317509267386054926466605050306227596158689972647927257952322418201152921683765336781027970835875093497 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G003082P01AtanSeries.hi) = N3.frac (66913625952619427831845292811548615550877677863096639276951236846317509267386054926466605050306227596158689972647927257952322418201152921683765336781027970835875093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082P01AtanShifted.lo = N3.frac (66913625952419591902251202907089825341507031287809852701589712787661622485488058114570991020717032404670497235080973031358939021226185810332491973638518607154537309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c06671b495e7b7ef
  have hBridge21 : q11EdgeS004G003082P01AtanShifted.hi = N3.frac (66913625952619427831845292811548615550877677863096639276951236846317509267386054926466605050306227596158689972647927257952322418201152921683765336781027970835875093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2c450b955662bcd8
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (66913625952419591902251202907089825341507031287809852701589712787661622485488058114570991020717032404670497235080973031358939021226185810332491973638518607154537309191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (66913625952419591902251202907089825341507031287809852701589712787661622485488058114570991020717032404670497235080973031358939021226185810332491973638518607154537309191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G003082P01AtanSeries.lo) = q11EdgeS004G003082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (66913625952619427831845292811548615550877677863096639276951236846317509267386054926466605050306227596158689972647927257952322418201152921683765336781027970835875093497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (66913625952619427831845292811548615550877677863096639276951236846317509267386054926466605050306227596158689972647927257952322418201152921683765336781027970835875093497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G003082P01AtanSeries.hi) = q11EdgeS004G003082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a387cd3326d998fd : q11EdgeS004G003082P01AtanPositive.lo = N3.frac (278217726270247836468336701445803117551465297484123164024856737830062307774140704528269597125607335051641112241227323177075593051500913490990181460748057667441132839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc3cf1a022d73037 : q11EdgeS004G003082P01AtanPositive.hi = N3.frac (278217726270447672399029378564707094245699881928285209789612368164783379130182847631152124201877282917803673638266894558675963980603722487718997433769266568713266256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P01AtanPositive_exact : atanP q11EdgeS004G003082P01AtanMagnitude = q11EdgeS004G003082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082P01AtanMagnitude q11EdgeS004G003082P01AtanReduced q11EdgeS004G003082P01AtanShifted q11EdgeS004G003082P01AtanPositive
    q11EdgeS004G003082P01AtanReduced_exact q11EdgeS004G003082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P01AtanMagnitude = N3.frac (199213191348602756167) (62617106205000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (62617106205000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62617106204999999999 rfl
  have hInt7 : (1 : Int) * 62617106205000000000 < (199213191348602756167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136596085143602756166 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082P01AtanShifted.lo = N3.frac (66913625952419591902251202907089825341507031287809852701589712787661622485488058114570991020717032404670497235080973031358939021226185810332491973638518607154537309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c06671b495e7b7ef
  have hBridge24 : q11EdgeS004G003082P01AtanShifted.hi = N3.frac (66913625952619427831845292811548615550877677863096639276951236846317509267386054926466605050306227596158689972647927257952322418201152921683765336781027970835875093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2c450b955662bcd8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (66913625952619427831845292811548615550877677863096639276951236846317509267386054926466605050306227596158689972647927257952322418201152921683765336781027970835875093497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (278217726270247836468336701445803117551465297484123164024856737830062307774140704528269597125607335051641112241227323177075593051500913490990181460748057667441132839943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P01AtanShifted.hi) = N3.frac (278217726270247836468336701445803117551465297484123164024856737830062307774140704528269597125607335051641112241227323177075593051500913490990181460748057667441132839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (66913625952419591902251202907089825341507031287809852701589712787661622485488058114570991020717032404670497235080973031358939021226185810332491973638518607154537309191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (278217726270447672399029378564707094245699881928285209789612368164783379130182847631152124201877282917803673638266894558675963980603722487718997433769266568713266256889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P01AtanShifted.lo) = N3.frac (278217726270447672399029378564707094245699881928285209789612368164783379130182847631152124201877282917803673638266894558675963980603722487718997433769266568713266256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082P01AtanPositive.lo = N3.frac (278217726270247836468336701445803117551465297484123164024856737830062307774140704528269597125607335051641112241227323177075593051500913490990181460748057667441132839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a387cd3326d998fd
  have hBridge46 : q11EdgeS004G003082P01AtanPositive.hi = N3.frac (278217726270447672399029378564707094245699881928285209789612368164783379130182847631152124201877282917803673638266894558675963980603722487718997433769266568713266256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc3cf1a022d73037
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (278217726270247836468336701445803117551465297484123164024856737830062307774140704528269597125607335051641112241227323177075593051500913490990181460748057667441132839943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (278217726270247836468336701445803117551465297484123164024856737830062307774140704528269597125607335051641112241227323177075593051500913490990181460748057667441132839943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P01AtanShifted.hi) = q11EdgeS004G003082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (278217726270447672399029378564707094245699881928285209789612368164783379130182847631152124201877282917803673638266894558675963980603722487718997433769266568713266256889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (278217726270447672399029378564707094245699881928285209789612368164783379130182847631152124201877282917803673638266894558675963980603722487718997433769266568713266256889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P01AtanShifted.lo) = q11EdgeS004G003082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082P01AtanValue_exact : atanI q11EdgeS004G003082P01AtanArgument = q11EdgeS004G003082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082P01AtanArgument q11EdgeS004G003082P01AtanMagnitude q11EdgeS004G003082P01AtanPositive q11EdgeS004G003082P01AtanValue
    q11EdgeS004G003082P01AtanMagnitude_exact q11EdgeS004G003082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P01AtanArgument = N3.frac (199213191348602756167) (62617106205000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (62617106205000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62617106204999999999 rfl
  have hInt7 : (0 : Int) * 62617106205000000000 ≤ (199213191348602756167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199213191348602756167 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P01AtanPositive.lo = N3.frac (278217726270247836468336701445803117551465297484123164024856737830062307774140704528269597125607335051641112241227323177075593051500913490990181460748057667441132839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a387cd3326d998fd
  have hBridge10 : q11EdgeS004G003082P01AtanPositive.hi = N3.frac (278217726270447672399029378564707094245699881928285209789612368164783379130182847631152124201877282917803673638266894558675963980603722487718997433769266568713266256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc3cf1a022d73037
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1392259171894 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (278217726270247836468336701445803117551465297484123164024856737830062307774140704528269597125607335051641112241227323177075593051500913490990181460748057667441132839943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179489940029761173090415180536662386995932000599243761326863215622688549384739755225683895450000887736601067052568888572779993269202860749066932526517645503177601056768 rfl
  have hInt13 : (278217726270247836468336701445803117551465297484123164024856737830062307774140704528269597125607335051641112241227323177075593051500913490990181460748057667441132839943 : Int) * 1099511627776 < ((1392259171894 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40227502859276123882372393238389450882889254613793153501966042574694059951410779709189836444522543264796439372999488502728528706537046769092194001482354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G003082P01AtanPositive.lo) = N3.frac (1392259171894) 1099511627776 := root129_rdn_cert (1392259171894 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1392259171896 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (278217726270447672399029378564707094245699881928285209789612368164783379130182847631152124201877282917803673638266894558675963980603722487718997433769266568713266256889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179494426584761214326928922879045925712649864510876726688122855033850355954488003628774644270533129023723317895769607680490482540780862972606505607581535917718963748863 rfl
  have hInt17 : (278217726270447672399029378564707094245699881928285209789612368164783379130182847631152124201877282917803673638266894558675963980603722487718997433769266568713266256889 : Int) * 1099511627776 ≤ (1392259171896 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40223016304276082645858650896005912166171390702160188140706403163532253381662531306099087623990301977674188529798769395018039434959044545552620920418464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G003082P01AtanPositive.hi) = N3.frac (1392259171896) 1099511627776 := root129_rup_cert (1392259171896 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082P01AtanValue.lo = N3.frac (696129585947) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G003082P01AtanValue.hi = N3.frac (174032396487) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1392259171894 : Int) * 549755813888 = (696129585947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082P01AtanPositive.lo) = q11EdgeS004G003082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1392259171896 : Int) * 137438953472 = (174032396487 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082P01AtanPositive.hi) = q11EdgeS004G003082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082P01 : EV := ⟨⟨((126804800813 : Rat) / 1099511627776), ((126804800817 : Rat) / 1099511627776)⟩, ⟨((1460611633941 : Rat) / 2199023255552), ((1460611633943 : Rat) / 2199023255552)⟩, ⟨((696129585947 : Rat) / 549755813888), ((174032396487 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G003082P01AtU_exact : edge q11EdgeS004G003082P01U q11EdgeS004G003082Y = q11EdgeS004G003082P01 := by
  refine q11Edge082_exact q11EdgeS004G003082P01U q11EdgeS004G003082Y q11EdgeS004G003082P01LogArgument q11EdgeS004G003082P01AtanArgument q11EdgeS004G003082P01LogValue q11EdgeS004G003082P01AtanValue q11EdgeS004G003082P01
    q11EdgeS004G003082P01LogArgument_exact q11EdgeS004G003082P01AtanArgument_exact q11EdgeS004G003082P01LogValue_exact q11EdgeS004G003082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P01U = N3.frac (199213191348602756167) (107476787226575102500) := rfl
  have hBridge5 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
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
  have hInt17 : 0 < (107476787226575102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107476787226575102499 rfl
  have hInt18 : (0 : Int) * 107476787226575102500 ≤ (199213191348602756167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199213191348602756167 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082P01LogValue.lo = N3.frac (1460611633941) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G003082P01LogValue.hi = N3.frac (1460611633943) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1460611633941 : Int) * (2199023255552 : Int) = (1460611633941 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.lo) = N3.frac (1460611633941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1460611633943 : Int) * (2199023255552 : Int) = (1460611633943 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.hi) = N3.frac (1460611633943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082P01AtanValue.lo = N3.frac (696129585947) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G003082P01AtanValue.hi = N3.frac (174032396487) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1460611633941 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-738411621611 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.lo) - (1 : Rat)) = N3.frac (-738411621611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3874491058086111327058657280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199213191348602756167 : Int) * (-738411621611 : Int) * (3874491058086111327058657280000 : Int) = (-2411497306065970445579319684017 : Int) * 107476787226575102500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.lo) - (1 : Rat))) = N3.frac (-2411497306065970445579319684017) (3874491058086111327058657280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (696129585947 : Int) * (184643714486916242930139136 : Int) = (136217563174018670316046875 : Int) * 42990714890630041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082P01AtanValue.lo) = N3.frac (136217563174018670316046875) (184643714486916242930139136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3874491058086111327058657280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2411497306065970445579319684017 : Int) * 184643714486916242930139136 + (136217563174018670316046875 : Int) * 3874491058086111327058657280000) * (236343954543252790950578094080000 : Int) = (27257145192719700824201499274963 : Int) * 3874491058086111327058657280000 * 184643714486916242930139136 := rfl
  have hBridge57 : ((q11EdgeS004G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P01AtanValue.lo)) = N3.frac (27257145192719700824201499274963) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1460611633943 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-738411621609 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.hi) - (1 : Rat)) = N3.frac (-738411621609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (107476787226575102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199213191348602756167 : Int) * (-738411621609 : Int) * (236343954543252790950578094080000 : Int) = (-147101335669625770797641295212703 : Int) * 107476787226575102500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.hi) - (1 : Rat))) = N3.frac (-147101335669625770797641295212703) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (46160928621729060732534784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (174032396487 : Int) * (46160928621729060732534784 : Int) = (34054390793553587193234375 : Int) * 42990714890630041 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082P01AtanValue.hi) = N3.frac (34054390793553587193234375) (46160928621729060732534784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (46160928621729060732534784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-147101335669625770797641295212703 : Int) * 46160928621729060732534784 + (34054390793553587193234375 : Int) * 236343954543252790950578094080000) * (236343954543252790950578094080000 : Int) = (27257145193368595631718704787297 : Int) * 236343954543252790950578094080000 * 46160928621729060732534784 := rfl
  have hBridge77 : ((q11EdgeS004G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P01AtanValue.hi)) = N3.frac (27257145193368595631718704787297) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (236343954543252790950578094080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (126804800813 : Int) * 236343954543252790950578094080000 ≤ (27257145192719700824201499274963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160114928127135136218677445132288 rfl
  have hInt80 : (27257145192719700824201499274963 : Int) * 1099511627776 < ((126804800813 : Int)+1) * 236343954543252790950578094080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76229026416117654731900648947711 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P01AtanValue.lo))) = N3.frac (126804800813) 1099511627776 := root129_rdn_cert (126804800813 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (236343954543252790950578094080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((126804800817 : Int)-1) * 236343954543252790950578094080000 < (27257145193368595631718704787297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164550450566013597360019547881471 rfl
  have hInt84 : (27257145193368595631718704787297 : Int) * 1099511627776 ≤ (126804800817 : Int) * 236343954543252790950578094080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71793503977239193590558546198528 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P01AtanValue.hi))) = N3.frac (126804800817) 1099511627776 := root129_rup_cert (126804800817 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082P01.g.lo = N3.frac (126804800813) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (126804800813 : Int) * 1099511627776 = (126804800813 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P01AtanValue.lo))) = q11EdgeS004G003082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082P01.g.hi = N3.frac (126804800817) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (126804800817 : Int) * 1099511627776 = (126804800817 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P01AtanValue.hi))) = q11EdgeS004G003082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082P01.l.lo = N3.frac (1460611633941) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1460611633941 : Int) * 2199023255552 = (1460611633941 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.lo) = q11EdgeS004G003082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082P01.l.hi = N3.frac (1460611633943) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1460611633943 : Int) * 2199023255552 = (1460611633943 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P01LogValue.hi) = q11EdgeS004G003082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082P01.a.lo = N3.frac (696129585947) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (696129585947 : Int) * 549755813888 = (696129585947 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G003082P01AtanValue.lo = q11EdgeS004G003082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082P01.a.hi = N3.frac (174032396487) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (174032396487 : Int) * 137438953472 = (174032396487 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G003082P01AtanValue.hi = q11EdgeS004G003082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082P01_exact : edge (q11EdgeS004G003082X - pinnedEdge 1) q11EdgeS004G003082Y = q11EdgeS004G003082P01 := by
  rw [q11EdgeS004G003082P01U_exact]
  exact q11EdgeS004G003082P01AtU_exact

end Li2Lean.P0.Q11Data
end
