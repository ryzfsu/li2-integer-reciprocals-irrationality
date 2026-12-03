/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G032.Coordinates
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
def q11EdgeS004G032082P04U : Rat := ((434855508037106950819 : Rat) / 404445669809923405000)
def q11EdgeS004G032082P04LogArgument : Rat := ((339778152573403927948987697903083684770761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082P04AtanArgument : Rat := ((434855508037106950819 : Rat) / 388173723612500000000)
theorem q11EdgeS004G032082P04U_exact : q11EdgeS004G032082X - pinnedEdge 4 = q11EdgeS004G032082P04U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 32 - (24 : Int) * 404445669809923405000) * (404445669809923405000 : Int) = (434855508037106950819 : Int) * 404445669809923405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G032082X - pinnedEdge 4) = N3.frac (434855508037106950819) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082P04U = N3.frac (434855508037106950819) (404445669809923405000) := rfl
  have hInt9 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434855508037106950819 : Int) * 404445669809923405000 = (434855508037106950819 : Int) * 404445669809923405000 := rfl
  have hBridge12 : (q11EdgeS004G032082X - pinnedEdge 4) = q11EdgeS004G032082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082P04LogArgument_exact : q11EdgeS004G032082P04U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082P04LogArgument := by
  have hBridge1 : q11EdgeS004G032082P04U = N3.frac (434855508037106950819) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434855508037106950819 : Int) * (434855508037106950819 : Int) * (163576299827997588403941811966794025000000 : Int) = (189099312870210387898831447903083684770761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082P04U * q11EdgeS004G032082P04U) = N3.frac (189099312870210387898831447903083684770761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04U ^ 2) = (q11EdgeS004G032082P04U * q11EdgeS004G032082P04U) := pow_two q11EdgeS004G032082P04U
  have hBridge8 : (q11EdgeS004G032082P04U ^ 2) = N3.frac (189099312870210387898831447903083684770761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt10 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77634744722500000 : Int) * (77634744722500000 : Int) * (6543051993119903536157672478671761 : Int) = (6027153588127741602006250000000000 : Int) * 80889133961984681 * 80889133961984681 := rfl
  have hBridge14 : (q11EdgeS004G032082Y * q11EdgeS004G032082Y) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G032082Y ^ 2) = (q11EdgeS004G032082Y * q11EdgeS004G032082Y) := pow_two q11EdgeS004G032082Y
  have hBridge16 : (q11EdgeS004G032082Y ^ 2) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := hBridge15.trans hBridge14
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((189099312870210387898831447903083684770761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (339778152573403927948987697903083684770761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082P04U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (339778152573403927948987697903083684770761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082P04LogArgument = N3.frac (339778152573403927948987697903083684770761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339778152573403927948987697903083684770761 : Int) * 163576299827997588403941811966794025000000 = (339778152573403927948987697903083684770761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082P04U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082P04AtanArgument_exact : q11EdgeS004G032082P04U / q11EdgeS004G032082Y = q11EdgeS004G032082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G032082P04U = N3.frac (434855508037106950819) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (434855508037106950819 : Int) * 80889133961984681 * (388173723612500000000 : Int) = (434855508037106950819 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082P04U / q11EdgeS004G032082Y) = N3.frac (434855508037106950819) (388173723612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082P04AtanArgument = N3.frac (434855508037106950819) (388173723612500000000) := rfl
  have hInt10 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (434855508037106950819 : Int) * 388173723612500000000 = (434855508037106950819 : Int) * 388173723612500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082P04U / q11EdgeS004G032082Y) = q11EdgeS004G032082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082P04LogK : Int := 1
def q11EdgeS004G032082P04LogDown : Rat := ((570972124341 : Rat) / 549755813888)
def q11EdgeS004G032082P04LogUp : Rat := ((1141944248683 : Rat) / 1099511627776)
def q11EdgeS004G032082P04LogY : Rat := ((21216310453 : Rat) / 1120727938229)
theorem q11EdgeS004G032082P04LogK_exact : logRed q11EdgeS004G032082P04LogArgument = q11EdgeS004G032082P04LogK := by
  have hBridge1 : q11EdgeS004G032082P04LogArgument = N3.frac (339778152573403927948987697903083684770761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-39487750895751134334830523665065673609159 : Int) * 339778152573403927948987697903083684770761 + (82023343618515087180991789354673315632817 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082P04LogArgument.num = (339778152573403927948987697903083684770761 : Int) ∧ q11EdgeS004G032082P04LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (-39487750895751134334830523665065673609159) (82023343618515087180991789354673315632817) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 339778152573403927948987697903083684770761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (339778152573403927948987697903083684770761 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 339778152573403927948987697903083684770761 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 163576299827997588403941811966794025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (163576299827997588403941811966794025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 163576299827997588403941811966794025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (327152599655995176807883623933588050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (339778152573403927948987697903083684770761 : Int) * 1 * (327152599655995176807883623933588050000000 : Int) = (339778152573403927948987697903083684770761 : Int) * 163576299827997588403941811966794025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082P04LogArgument / pow2z (1 : Int)) = N3.frac (339778152573403927948987697903083684770761) (327152599655995176807883623933588050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (327152599655995176807883623933588050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327152599655995176807883623933588049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (339778152573403927948987697903083684770761 : Int) * 3 ≤ (4 : Int) * 327152599655995176807883623933588050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289275940903768923384571402025101145687717 rfl
  have hBridge42 : (q11EdgeS004G032082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (327152599655995176807883623933588050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327152599655995176807883623933588049999999 rfl
  have hInt45 : (2 : Int) * 327152599655995176807883623933588050000000 ≤ (339778152573403927948987697903083684770761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365029258408221430231195845842074954312283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G032082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 339778152573403927948987697903083684770761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G032082P04LogDown_exact : rdn (q11EdgeS004G032082P04LogArgument / pow2z q11EdgeS004G032082P04LogK) = q11EdgeS004G032082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P04LogArgument = N3.frac (339778152573403927948987697903083684770761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327152599655995176807883623933588050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (339778152573403927948987697903083684770761 : Int) * 1 * (327152599655995176807883623933588050000000 : Int) = (339778152573403927948987697903083684770761 : Int) * 163576299827997588403941811966794025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P04LogArgument / pow2z q11EdgeS004G032082P04LogK) = N3.frac (339778152573403927948987697903083684770761) (327152599655995176807883623933588050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (327152599655995176807883623933588050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1141944248682 : Int) * 327152599655995176807883623933588050000000 ≤ (339778152573403927948987697903083684770761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176892307449268825485844910504038420257536 rfl
  have hInt18 : (339778152573403927948987697903083684770761 : Int) * 1099511627776 < ((1141944248682 : Int)+1) * 327152599655995176807883623933588050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150260292206726351322038713429549629742463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082P04LogArgument / pow2z q11EdgeS004G032082P04LogK)) = N3.frac (1141944248682) 1099511627776 := root129_rdn_cert (1141944248682 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P04LogDown = N3.frac (570972124341) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1141944248682 : Int) * 549755813888 = (570972124341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082P04LogArgument / pow2z q11EdgeS004G032082P04LogK)) = q11EdgeS004G032082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P04LogUp_exact : rup (q11EdgeS004G032082P04LogArgument / pow2z q11EdgeS004G032082P04LogK) = q11EdgeS004G032082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P04LogArgument = N3.frac (339778152573403927948987697903083684770761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327152599655995176807883623933588050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (339778152573403927948987697903083684770761 : Int) * 1 * (327152599655995176807883623933588050000000 : Int) = (339778152573403927948987697903083684770761 : Int) * 163576299827997588403941811966794025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P04LogArgument / pow2z q11EdgeS004G032082P04LogK) = N3.frac (339778152573403927948987697903083684770761) (327152599655995176807883623933588050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (327152599655995176807883623933588050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1141944248683 : Int)-1) * 327152599655995176807883623933588050000000 < (339778152573403927948987697903083684770761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176892307449268825485844910504038420257535 rfl
  have hInt18 : (339778152573403927948987697903083684770761 : Int) * 1099511627776 ≤ (1141944248683 : Int) * 327152599655995176807883623933588050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150260292206726351322038713429549629742464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082P04LogArgument / pow2z q11EdgeS004G032082P04LogK)) = N3.frac (1141944248683) 1099511627776 := root129_rup_cert (1141944248683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P04LogUp = N3.frac (1141944248683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1141944248683 : Int) * 1099511627776 = (1141944248683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082P04LogArgument / pow2z q11EdgeS004G032082P04LogK)) = q11EdgeS004G032082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P04LogY_exact : logCoordinate q11EdgeS004G032082P04LogDown = q11EdgeS004G032082P04LogY := by
  have hBridge1 : q11EdgeS004G032082P04LogDown = N3.frac (570972124341) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((570972124341 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (21216310453 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082P04LogDown - (1 : Rat)) = N3.frac (21216310453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((570972124341 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1120727938229 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082P04LogDown + (1 : Rat)) = N3.frac (1120727938229) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21216310453 : Int) * 549755813888 * (1120727938229 : Int) = (21216310453 : Int) * 549755813888 * (1120727938229 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082P04LogDown - (1 : Rat)) / (q11EdgeS004G032082P04LogDown + (1 : Rat))) = N3.frac (21216310453) (1120727938229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082P04LogDown = ((q11EdgeS004G032082P04LogDown - (1 : Rat)) / (q11EdgeS004G032082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082P04LogDown = N3.frac (21216310453) (1120727938229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt23 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21216310453 : Int) * 1120727938229 = (21216310453 : Int) * 1120727938229 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082P04LogDown = q11EdgeS004G032082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082P04LogH0 : Rat := ((10833208746658548945812505847595546876362723807382897298194269019486138104943443128937183778210807129412271155702796128870028 : Rat) / 10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465)
def q11EdgeS004G032082P04LogH1 : Rat := ((2875258990835917636925181272977654691472106910578302664712895587025215647902232862193305892342651907 : Rat) / 8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865)
def q11EdgeS004G032082P04LogH2 : Rat := ((1373553608118051283960567683859743256542373482431672464286264795087792184928 : Rat) / 6866009968040239207126410977953513017245239355541412897641836829269781329265)
def q11EdgeS004G032082P04LogH3 : Rat := ((156227348152032942561982128341973897543596140633535 : Rat) / 1093286608114803459490423727726633932382980961031333)
def q11EdgeS004G032082P04LogH4 : Rat := ((13820393413260420329807732 : Rat) / 124347080041175498725987659)
def q11EdgeS004G032082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P04LogP1 : Rat := ((450131829238077065209 : Rat) / 1256031111527025239656441)
def q11EdgeS004G032082P04LogP2 : Rat := ((202618663693217370667639563500530438213681 : Rat) / 1577614153123814515859197298306831071259712786481)
def q11EdgeS004G032082P04LogP3 : Rat := ((91205109726002686761846100558706556848919802797236876912924329 : Rat) / 1981532458308871344048026256263640120417096495105746868006302115229374121)
def q11EdgeS004G032082P04LogP4 : Rat := ((41054322876825123106655414440117739444634299775055697002831686501185533090215569761 : Rat) / 2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361)
def q11EdgeS004G032082P04LogP5 : Rat := ((18479857454675927081806199083435862797111512873277981101458434430883359963032949638122702350856685545049 : Rat) / 3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201)
def q11EdgeS004G032082P04LogP6 : Rat := ((8318372040132189887893962470782812061744457145522757645802964518125890244829862501265075516024671141198972986143238480100241 : Rat) / 3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641)
theorem q11EdgeS004G032082P04LogH6_exact : hsum (q11EdgeS004G032082P04LogY ^ 2) 6 0 = q11EdgeS004G032082P04LogH6 := by
  have hBridge1 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt2 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge6 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge8 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082P04LogH5_exact : hsum (q11EdgeS004G032082P04LogY ^ 2) 5 1 = q11EdgeS004G032082P04LogH5 := by
  have hBridge1 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt2 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge6 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge8 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (450131829238077065209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1256031111527025239656441 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH6)) = q11EdgeS004G032082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 5 0 q11EdgeS004G032082P04LogH6 q11EdgeS004G032082P04LogH5 q11EdgeS004G032082P04LogH6_exact hBridge32
theorem q11EdgeS004G032082P04LogH4_exact : hsum (q11EdgeS004G032082P04LogY ^ 2) 4 2 = q11EdgeS004G032082P04LogH4 := by
  have hBridge1 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt2 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge6 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge8 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P04LogH4 = N3.frac (13820393413260420329807732) (124347080041175498725987659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13816342226797277636220851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (450131829238077065209 : Int) * (1 : Int) * (13816342226797277636220851 : Int) = (450131829238077065209 : Int) * 1256031111527025239656441 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH5) = N3.frac (450131829238077065209) (13816342226797277636220851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13816342226797277636220851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124347080041175498725987659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13816342226797277636220851 + (450131829238077065209 : Int) * 9) * (124347080041175498725987659 : Int) = (13820393413260420329807732 : Int) * 9 * 13816342226797277636220851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH5)) = N3.frac (13820393413260420329807732) (124347080041175498725987659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124347080041175498725987659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124347080041175498725987659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13820393413260420329807732 : Int) * 124347080041175498725987659 = (13820393413260420329807732 : Int) * 124347080041175498725987659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH5)) = q11EdgeS004G032082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 4 1 q11EdgeS004G032082P04LogH5 q11EdgeS004G032082P04LogH4 q11EdgeS004G032082P04LogH5_exact hBridge32
theorem q11EdgeS004G032082P04LogH3_exact : hsum (q11EdgeS004G032082P04LogY ^ 2) 3 3 = q11EdgeS004G032082P04LogH3 := by
  have hBridge1 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt2 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge6 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge8 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P04LogH3 = N3.frac (156227348152032942561982128341973897543596140633535) (1093286608114803459490423727726633932382980961031333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P04LogH4 = N3.frac (13820393413260420329807732) (124347080041175498725987659) := rfl
  have hInt19 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124347080041175498725987659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156183801159257637070060532532376276054711565861619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (450131829238077065209 : Int) * (13820393413260420329807732 : Int) * (156183801159257637070060532532376276054711565861619 : Int) = (6220998967900784560227972799660212697796395988 : Int) * 1256031111527025239656441 * 124347080041175498725987659 := rfl
  have hBridge23 : ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH4) = N3.frac (6220998967900784560227972799660212697796395988) (156183801159257637070060532532376276054711565861619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156183801159257637070060532532376276054711565861619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1093286608114803459490423727726633932382980961031333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 156183801159257637070060532532376276054711565861619 + (6220998967900784560227972799660212697796395988 : Int) * 7) * (1093286608114803459490423727726633932382980961031333 : Int) = (156227348152032942561982128341973897543596140633535 : Int) * 7 * 156183801159257637070060532532376276054711565861619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH4)) = N3.frac (156227348152032942561982128341973897543596140633535) (1093286608114803459490423727726633932382980961031333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1093286608114803459490423727726633932382980961031333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1093286608114803459490423727726633932382980961031333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156227348152032942561982128341973897543596140633535 : Int) * 1093286608114803459490423727726633932382980961031333 = (156227348152032942561982128341973897543596140633535 : Int) * 1093286608114803459490423727726633932382980961031333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH4)) = q11EdgeS004G032082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 3 2 q11EdgeS004G032082P04LogH4 q11EdgeS004G032082P04LogH3 q11EdgeS004G032082P04LogH4_exact hBridge32
theorem q11EdgeS004G032082P04LogH2_exact : hsum (q11EdgeS004G032082P04LogY ^ 2) 2 4 = q11EdgeS004G032082P04LogH2 := by
  have hBridge1 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt2 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge6 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge8 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P04LogH2 = N3.frac (1373553608118051283960567683859743256542373482431672464286264795087792184928) (6866009968040239207126410977953513017245239355541412897641836829269781329265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P04LogH3 = N3.frac (156227348152032942561982128341973897543596140633535) (1093286608114803459490423727726633932382980961031333) := rfl
  have hInt19 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1093286608114803459490423727726633932382980961031333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1373201993608047841425282195590702603449047871108282579528367365853956265853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (450131829238077065209 : Int) * (156227348152032942561982128341973897543596140633535 : Int) * (1373201993608047841425282195590702603449047871108282579528367365853956265853 : Int) = (70322902000688507057097653808130618665122264677976951579485846767183815 : Int) * 1256031111527025239656441 * 1093286608114803459490423727726633932382980961031333 := rfl
  have hBridge23 : ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH3) = N3.frac (70322902000688507057097653808130618665122264677976951579485846767183815) (1373201993608047841425282195590702603449047871108282579528367365853956265853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1373201993608047841425282195590702603449047871108282579528367365853956265853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6866009968040239207126410977953513017245239355541412897641836829269781329265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1373201993608047841425282195590702603449047871108282579528367365853956265853 + (70322902000688507057097653808130618665122264677976951579485846767183815 : Int) * 5) * (6866009968040239207126410977953513017245239355541412897641836829269781329265 : Int) = (1373553608118051283960567683859743256542373482431672464286264795087792184928 : Int) * 5 * 1373201993608047841425282195590702603449047871108282579528367365853956265853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH3)) = N3.frac (1373553608118051283960567683859743256542373482431672464286264795087792184928) (6866009968040239207126410977953513017245239355541412897641836829269781329265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6866009968040239207126410977953513017245239355541412897641836829269781329265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6866009968040239207126410977953513017245239355541412897641836829269781329265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1373553608118051283960567683859743256542373482431672464286264795087792184928 : Int) * 6866009968040239207126410977953513017245239355541412897641836829269781329265 = (1373553608118051283960567683859743256542373482431672464286264795087792184928 : Int) * 6866009968040239207126410977953513017245239355541412897641836829269781329265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH3)) = q11EdgeS004G032082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 2 3 q11EdgeS004G032082P04LogH3 q11EdgeS004G032082P04LogH2 q11EdgeS004G032082P04LogH3_exact hBridge32
theorem q11EdgeS004G032082P04LogH1_exact : hsum (q11EdgeS004G032082P04LogY ^ 2) 1 5 = q11EdgeS004G032082P04LogH1 := by
  have hBridge1 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt2 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge6 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge8 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P04LogH1 = N3.frac (2875258990835917636925181272977654691472106910578302664712895587025215647902232862193305892342651907) (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P04LogH2 = N3.frac (1373553608118051283960567683859743256542373482431672464286264795087792184928) (6866009968040239207126410977953513017245239355541412897641836829269781329265) := rfl
  have hInt19 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6866009968040239207126410977953513017245239355541412897641836829269781329265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (450131829238077065209 : Int) * (1373553608118051283960567683859743256542373482431672464286264795087792184928 : Int) * (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 : Int) = (618280198178739284292947222715566259792768983745904761326631252957988899036704196202944042969952 : Int) * 1256031111527025239656441 * 6866009968040239207126410977953513017245239355541412897641836829269781329265 := rfl
  have hBridge23 : ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH2) = N3.frac (618280198178739284292947222715566259792768983745904761326631252957988899036704196202944042969952) (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 + (618280198178739284292947222715566259792768983745904761326631252957988899036704196202944042969952 : Int) * 3) * (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 : Int) = (2875258990835917636925181272977654691472106910578302664712895587025215647902232862193305892342651907 : Int) * 3 * 8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH2)) = N3.frac (2875258990835917636925181272977654691472106910578302664712895587025215647902232862193305892342651907) (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2875258990835917636925181272977654691472106910578302664712895587025215647902232862193305892342651907 : Int) * 8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 = (2875258990835917636925181272977654691472106910578302664712895587025215647902232862193305892342651907 : Int) * 8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH2)) = q11EdgeS004G032082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 1 4 q11EdgeS004G032082P04LogH2 q11EdgeS004G032082P04LogH1 q11EdgeS004G032082P04LogH2_exact hBridge32
theorem q11EdgeS004G032082P04LogH0_exact : hsum (q11EdgeS004G032082P04LogY ^ 2) 0 6 = q11EdgeS004G032082P04LogH0 := by
  have hBridge1 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt2 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge6 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge8 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P04LogH0 = N3.frac (10833208746658548945812505847595546876362723807382897298194269019486138104943443128937183778210807129412271155702796128870028) (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P04LogH1 = N3.frac (2875258990835917636925181272977654691472106910578302664712895587025215647902232862193305892342651907) (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865) := rfl
  have hInt19 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (450131829238077065209 : Int) * (2875258990835917636925181272977654691472106910578302664712895587025215647902232862193305892342651907 : Int) * (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 : Int) = (1294245589078199067056496079227569550583616911723640399337159545881079494645062691575884810065773395302793374834827203563 : Int) * 1256031111527025239656441 * 8623922131913216692922664977264817375636942424783670279854706867316772977009588473991308844899045865 := rfl
  have hBridge23 : ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH1) = N3.frac (1294245589078199067056496079227569550583616911723640399337159545881079494645062691575884810065773395302793374834827203563) (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 + (1294245589078199067056496079227569550583616911723640399337159545881079494645062691575884810065773395302793374834827203563 : Int) * 1) * (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 : Int) = (10833208746658548945812505847595546876362723807382897298194269019486138104943443128937183778210807129412271155702796128870028 : Int) * 1 * 10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH1)) = N3.frac (10833208746658548945812505847595546876362723807382897298194269019486138104943443128937183778210807129412271155702796128870028) (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10833208746658548945812505847595546876362723807382897298194269019486138104943443128937183778210807129412271155702796128870028 : Int) * 10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 = (10833208746658548945812505847595546876362723807382897298194269019486138104943443128937183778210807129412271155702796128870028 : Int) * 10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P04LogY ^ 2) * q11EdgeS004G032082P04LogH1)) = q11EdgeS004G032082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 0 5 q11EdgeS004G032082P04LogH1 q11EdgeS004G032082P04LogH0 q11EdgeS004G032082P04LogH1_exact hBridge32
theorem q11EdgeS004G032082P04LogP0_exact : (q11EdgeS004G032082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P04LogP0 := by
  have hBridge1 : q11EdgeS004G032082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082P04LogP1_exact : (q11EdgeS004G032082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P04LogP1 := by
  have hBridge1 : q11EdgeS004G032082P04LogP1 = N3.frac (450131829238077065209) (1256031111527025239656441) := rfl
  have hBridge2 : q11EdgeS004G032082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt4 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge8 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge10 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (450131829238077065209 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1 * 1256031111527025239656441 := rfl
  have hBridge15 : (q11EdgeS004G032082P04LogP0 * (q11EdgeS004G032082P04LogY ^ 2)) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (450131829238077065209 : Int) * 1256031111527025239656441 = (450131829238077065209 : Int) * 1256031111527025239656441 := rfl
  have hBridge19 : (q11EdgeS004G032082P04LogP0 * (q11EdgeS004G032082P04LogY ^ 2)) = q11EdgeS004G032082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 0 q11EdgeS004G032082P04LogP0 q11EdgeS004G032082P04LogP1 q11EdgeS004G032082P04LogP0_exact hBridge19
theorem q11EdgeS004G032082P04LogP2_exact : (q11EdgeS004G032082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P04LogP2 := by
  have hBridge1 : q11EdgeS004G032082P04LogP2 = N3.frac (202618663693217370667639563500530438213681) (1577614153123814515859197298306831071259712786481) := rfl
  have hBridge2 : q11EdgeS004G032082P04LogP1 = N3.frac (450131829238077065209) (1256031111527025239656441) := rfl
  have hBridge3 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt4 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge8 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge10 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge9.trans hBridge8
  have hInt11 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1577614153123814515859197298306831071259712786481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (450131829238077065209 : Int) * (450131829238077065209 : Int) * (1577614153123814515859197298306831071259712786481 : Int) = (202618663693217370667639563500530438213681 : Int) * 1256031111527025239656441 * 1256031111527025239656441 := rfl
  have hBridge15 : (q11EdgeS004G032082P04LogP1 * (q11EdgeS004G032082P04LogY ^ 2)) = N3.frac (202618663693217370667639563500530438213681) (1577614153123814515859197298306831071259712786481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1577614153123814515859197298306831071259712786481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1577614153123814515859197298306831071259712786481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202618663693217370667639563500530438213681 : Int) * 1577614153123814515859197298306831071259712786481 = (202618663693217370667639563500530438213681 : Int) * 1577614153123814515859197298306831071259712786481 := rfl
  have hBridge19 : (q11EdgeS004G032082P04LogP1 * (q11EdgeS004G032082P04LogY ^ 2)) = q11EdgeS004G032082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 1 q11EdgeS004G032082P04LogP1 q11EdgeS004G032082P04LogP2 q11EdgeS004G032082P04LogP1_exact hBridge19
theorem q11EdgeS004G032082P04LogP3_exact : (q11EdgeS004G032082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P04LogP3 := by
  have hBridge1 : q11EdgeS004G032082P04LogP3 = N3.frac (91205109726002686761846100558706556848919802797236876912924329) (1981532458308871344048026256263640120417096495105746868006302115229374121) := rfl
  have hBridge2 : q11EdgeS004G032082P04LogP2 = N3.frac (202618663693217370667639563500530438213681) (1577614153123814515859197298306831071259712786481) := rfl
  have hBridge3 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt4 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge8 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge10 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge9.trans hBridge8
  have hInt11 : (1577614153123814515859197298306831071259712786481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1981532458308871344048026256263640120417096495105746868006302115229374121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202618663693217370667639563500530438213681 : Int) * (450131829238077065209 : Int) * (1981532458308871344048026256263640120417096495105746868006302115229374121 : Int) = (91205109726002686761846100558706556848919802797236876912924329 : Int) * 1577614153123814515859197298306831071259712786481 * 1256031111527025239656441 := rfl
  have hBridge15 : (q11EdgeS004G032082P04LogP2 * (q11EdgeS004G032082P04LogY ^ 2)) = N3.frac (91205109726002686761846100558706556848919802797236876912924329) (1981532458308871344048026256263640120417096495105746868006302115229374121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1981532458308871344048026256263640120417096495105746868006302115229374121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1981532458308871344048026256263640120417096495105746868006302115229374121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91205109726002686761846100558706556848919802797236876912924329 : Int) * 1981532458308871344048026256263640120417096495105746868006302115229374121 = (91205109726002686761846100558706556848919802797236876912924329 : Int) * 1981532458308871344048026256263640120417096495105746868006302115229374121 := rfl
  have hBridge19 : (q11EdgeS004G032082P04LogP2 * (q11EdgeS004G032082P04LogY ^ 2)) = q11EdgeS004G032082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 2 q11EdgeS004G032082P04LogP2 q11EdgeS004G032082P04LogP3 q11EdgeS004G032082P04LogP2_exact hBridge19
theorem q11EdgeS004G032082P04LogP4_exact : (q11EdgeS004G032082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P04LogP4 := by
  have hBridge1 : q11EdgeS004G032082P04LogP4 = N3.frac (41054322876825123106655414440117739444634299775055697002831686501185533090215569761) (2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361) := rfl
  have hBridge2 : q11EdgeS004G032082P04LogP3 = N3.frac (91205109726002686761846100558706556848919802797236876912924329) (1981532458308871344048026256263640120417096495105746868006302115229374121) := rfl
  have hBridge3 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt4 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge8 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge10 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge9.trans hBridge8
  have hInt11 : (1981532458308871344048026256263640120417096495105746868006302115229374121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91205109726002686761846100558706556848919802797236876912924329 : Int) * (450131829238077065209 : Int) * (2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361 : Int) = (41054322876825123106655414440117739444634299775055697002831686501185533090215569761 : Int) * 1981532458308871344048026256263640120417096495105746868006302115229374121 * 1256031111527025239656441 := rfl
  have hBridge15 : (q11EdgeS004G032082P04LogP3 * (q11EdgeS004G032082P04LogY ^ 2)) = N3.frac (41054322876825123106655414440117739444634299775055697002831686501185533090215569761) (2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41054322876825123106655414440117739444634299775055697002831686501185533090215569761 : Int) * 2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361 = (41054322876825123106655414440117739444634299775055697002831686501185533090215569761 : Int) * 2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361 := rfl
  have hBridge19 : (q11EdgeS004G032082P04LogP3 * (q11EdgeS004G032082P04LogY ^ 2)) = q11EdgeS004G032082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 3 q11EdgeS004G032082P04LogP3 q11EdgeS004G032082P04LogP4 q11EdgeS004G032082P04LogP3_exact hBridge19
theorem q11EdgeS004G032082P04LogP5_exact : (q11EdgeS004G032082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P04LogP5 := by
  have hBridge1 : q11EdgeS004G032082P04LogP5 = N3.frac (18479857454675927081806199083435862797111512873277981101458434430883359963032949638122702350856685545049) (3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201) := rfl
  have hBridge2 : q11EdgeS004G032082P04LogP4 = N3.frac (41054322876825123106655414440117739444634299775055697002831686501185533090215569761) (2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361) := rfl
  have hBridge3 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt4 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge8 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge10 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge9.trans hBridge8
  have hInt11 : (2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41054322876825123106655414440117739444634299775055697002831686501185533090215569761 : Int) * (450131829238077065209 : Int) * (3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201 : Int) = (18479857454675927081806199083435862797111512873277981101458434430883359963032949638122702350856685545049 : Int) * 2488866416136570474147955260393886688495510079302646545412613814521435202600169833763725496363361 * 1256031111527025239656441 := rfl
  have hBridge15 : (q11EdgeS004G032082P04LogP4 * (q11EdgeS004G032082P04LogY ^ 2)) = N3.frac (18479857454675927081806199083435862797111512873277981101458434430883359963032949638122702350856685545049) (3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18479857454675927081806199083435862797111512873277981101458434430883359963032949638122702350856685545049 : Int) * 3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201 = (18479857454675927081806199083435862797111512873277981101458434430883359963032949638122702350856685545049 : Int) * 3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201 := rfl
  have hBridge19 : (q11EdgeS004G032082P04LogP4 * (q11EdgeS004G032082P04LogY ^ 2)) = q11EdgeS004G032082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 4 q11EdgeS004G032082P04LogP4 q11EdgeS004G032082P04LogP5 q11EdgeS004G032082P04LogP4_exact hBridge19
theorem q11EdgeS004G032082P04LogP6_exact : (q11EdgeS004G032082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P04LogP6 := by
  have hBridge1 : q11EdgeS004G032082P04LogP6 = N3.frac (8318372040132189887893962470782812061744457145522757645802964518125890244829862501265075516024671141198972986143238480100241) (3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641) := rfl
  have hBridge2 : q11EdgeS004G032082P04LogP5 = N3.frac (18479857454675927081806199083435862797111512873277981101458434430883359963032949638122702350856685545049) (3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201) := rfl
  have hBridge3 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hInt4 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge8 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge10 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge9.trans hBridge8
  have hInt11 : (3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18479857454675927081806199083435862797111512873277981101458434430883359963032949638122702350856685545049 : Int) * (450131829238077065209 : Int) * (3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641 : Int) = (8318372040132189887893962470782812061744457145522757645802964518125890244829862501265075516024671141198972986143238480100241 : Int) * 3126093651102300359811096493944103696049679708649689367328984663763421940966464088382570820606274561621058690426540058201 * 1256031111527025239656441 := rfl
  have hBridge15 : (q11EdgeS004G032082P04LogP5 * (q11EdgeS004G032082P04LogY ^ 2)) = N3.frac (8318372040132189887893962470782812061744457145522757645802964518125890244829862501265075516024671141198972986143238480100241) (3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8318372040132189887893962470782812061744457145522757645802964518125890244829862501265075516024671141198972986143238480100241 : Int) * 3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641 = (8318372040132189887893962470782812061744457145522757645802964518125890244829862501265075516024671141198972986143238480100241 : Int) * 3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641 := rfl
  have hBridge19 : (q11EdgeS004G032082P04LogP5 * (q11EdgeS004G032082P04LogY ^ 2)) = q11EdgeS004G032082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04LogY ^ 2) 5 q11EdgeS004G032082P04LogP5 q11EdgeS004G032082P04LogP6 q11EdgeS004G032082P04LogP5_exact hBridge19
def q11EdgeS004G032082P04LogPositive : QI := ⟨((803757695003 : Rat) / 1099511627776), ((803757695005 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P04LogPositive_exact : logPos q11EdgeS004G032082P04LogArgument q11EdgeS004G032082P04LogK = q11EdgeS004G032082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082P04LogArgument q11EdgeS004G032082P04LogK q11EdgeS004G032082P04LogDown q11EdgeS004G032082P04LogUp q11EdgeS004G032082P04LogY q11EdgeS004G032082P04LogH0 q11EdgeS004G032082P04LogP6 q11EdgeS004G032082P04LogPositive
    q11EdgeS004G032082P04LogDown_exact q11EdgeS004G032082P04LogUp_exact q11EdgeS004G032082P04LogY_exact q11EdgeS004G032082P04LogH0_exact q11EdgeS004G032082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P04LogDown = N3.frac (570972124341) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082P04LogUp = N3.frac (1141944248683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082P04LogY = N3.frac (21216310453) (1120727938229) := rfl
  have hBridge7 : q11EdgeS004G032082P04LogH0 = N3.frac (10833208746658548945812505847595546876362723807382897298194269019486138104943443128937183778210807129412271155702796128870028) (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465) := rfl
  have hBridge8 : q11EdgeS004G032082P04LogP6 = N3.frac (8318372040132189887893962470782812061744457145522757645802964518125890244829862501265075516024671141198972986143238480100241) (3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (570972124341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570972124340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1120727938229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120727938228 rfl
  have hInt15 : (0 : Int) * 1120727938229 ≤ (21216310453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21216310453 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G032082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21216310453 : Int) * (10833208746658548945812505847595546876362723807382897298194269019486138104943443128937183778210807129412271155702796128870028 : Int) * (12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485 : Int) = (229840719971262800820853998392465026109225955734129722521104527822817812564513183430280998974035980937316492267207624070273110134802684 : Int) * 1120727938229 * 10831914501069470746745449351516319306812140190471173657794931859940257025448798066245607893400741356016968362327961301666465 := rfl
  have hBridge21 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogH0) = N3.frac (229840719971262800820853998392465026109225955734129722521104527822817812564513183430280998974035980937316492267207624070273110134802684) (12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (229840719971262800820853998392465026109225955734129722521104527822817812564513183430280998974035980937316492267207624070273110134802684 : Int) * (12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485 : Int) = (459681439942525601641707996784930052218451911468259445042209055645635625129026366860561997948071961874632984534415248140546220269605368 : Int) * 1 * 12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogH0)) = N3.frac (459681439942525601641707996784930052218451911468259445042209055645635625129026366860561997948071961874632984534415248140546220269605368) (12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4400505617592423295160198865693648390265842195195458675643656326629945420784978724359023108179683218744845296882467105565749445930915058727185061243299942789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21216310453 : Int) * (8318372040132189887893962470782812061744457145522757645802964518125890244829862501265075516024671141198972986143238480100241 : Int) * (4400505617592423295160198865693648390265842195195458675643656326629945420784978724359023108179683218744845296882467105565749445930915058727185061243299942789 : Int) = (176485163666999515820305574124459082638323407551365025190035107684302433171314540992142947394468599338907209518775414720622575616119173 : Int) * 1120727938229 * 3926470883331598951249899782419291612316194812281952824514212413446759973699942412233981710356988894010327455720214336448370365229744317384522641 := rfl
  have hBridge31 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) = N3.frac (176485163666999515820305574124459082638323407551365025190035107684302433171314540992142947394468599338907209518775414720622575616119173) (4400505617592423295160198865693648390265842195195458675643656326629945420784978724359023108179683218744845296882467105565749445930915058727185061243299942789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1120727938229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (21216310453 : Int) * (21216310453 : Int) * (1256031111527025239656441 : Int) = (450131829238077065209 : Int) * 1120727938229 * 1120727938229 := rfl
  have hBridge36 : (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) = N3.frac (450131829238077065209) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G032082P04LogY ^ 2) = (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogY) := pow_two q11EdgeS004G032082P04LogY
  have hBridge38 : (q11EdgeS004G032082P04LogY ^ 2) = N3.frac (450131829238077065209) (1256031111527025239656441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1256031111527025239656441 - (450131829238077065209 : Int) * 1) * (1256031111527025239656441 : Int) = (1255580979697787162591232 : Int) * 1 * 1256031111527025239656441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2)) = N3.frac (1255580979697787162591232) (1256031111527025239656441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4400505617592423295160198865693648390265842195195458675643656326629945420784978724359023108179683218744845296882467105565749445930915058727185061243299942789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1256031111527025239656441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4398928580507082999644687367427811527476745419132547129996050678635870579801630408888783512675615712660791138909944036425462976145343659354436145082666057728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1255580979697787162591232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (176485163666999515820305574124459082638323407551365025190035107684302433171314540992142947394468599338907209518775414720622575616119173 : Int) * 1256031111527025239656441 * (4398928580507082999644687367427811527476745419132547129996050678635870579801630408888783512675615712660791138909944036425462976145343659354436145082666057728 : Int) = (176485163666999515820305574124459082638323407551365025190035107684302433171314540992142947394468599338907209518775414720622575616119173 : Int) * 4400505617592423295160198865693648390265842195195458675643656326629945420784978724359023108179683218744845296882467105565749445930915058727185061243299942789 * (1255580979697787162591232 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) / ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2))) = N3.frac (176485163666999515820305574124459082638323407551365025190035107684302433171314540992142947394468599338907209518775414720622575616119173) (4398928580507082999644687367427811527476745419132547129996050678635870579801630408888783512675615712660791138909944036425462976145343659354436145082666057728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4398928580507082999644687367427811527476745419132547129996050678635870579801630408888783512675615712660791138909944036425462976145343659354436145082666057728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2199464290253541499822343683713905763738372709566273564998025339317935289900815204444391756337807856330395569454972018212731488072671829677218072541333028864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (176485163666999515820305574124459082638323407551365025190035107684302433171314540992142947394468599338907209518775414720622575616119173 : Int) * (2199464290253541499822343683713905763738372709566273564998025339317935289900815204444391756337807856330395569454972018212731488072671829677218072541333028864 : Int) = (176485163666999515820305574124459082638323407551365025190035107684302433171314540992142947394468599338907209518775414720622575616119173 : Int) * 1 * 4398928580507082999644687367427811527476745419132547129996050678635870579801630408888783512675615712660791138909944036425462976145343659354436145082666057728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) / ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2)))) = N3.frac (176485163666999515820305574124459082638323407551365025190035107684302433171314540992142947394468599338907209518775414720622575616119173) (2199464290253541499822343683713905763738372709566273564998025339317935289900815204444391756337807856330395569454972018212731488072671829677218072541333028864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G032082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G032082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G032082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G032082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1141944248683 : Int) * 549755813888 - (570972124341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G032082P04LogUp - q11EdgeS004G032082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1141944248682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (570972124341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1141944248682 : Int) = (1 : Int) * 1099511627776 * (570972124341 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G032082P04LogUp - q11EdgeS004G032082P04LogDown) / q11EdgeS004G032082P04LogDown) = N3.frac (1) (1141944248682) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2199464290253541499822343683713905763738372709566273564998025339317935289900815204444391756337807856330395569454972018212731488072671829677218072541333028864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((459681439942525601641707996784930052218451911468259445042209055645635625129026366860561997948071961874632984534415248140546220269605368 : Int) * 2199464290253541499822343683713905763738372709566273564998025339317935289900815204444391756337807856330395569454972018212731488072671829677218072541333028864 - (176485163666999515820305574124459082638323407551365025190035107684302433171314540992142947394468599338907209518775414720622575616119173 : Int) * 12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485) * (846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640 : Int) = (32064848483995878128554636190730460065856779061012730442196762941821205056282027147539167126835883249381419787837562294018824551148031024081532502783623948027 : Int) * 12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485 * 2199464290253541499822343683713905763738372709566273564998025339317935289900815204444391756337807856330395569454972018212731488072671829677218072541333028864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) / ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2))))) = N3.frac (32064848483995878128554636190730460065856779061012730442196762941821205056282027147539167126835883249381419787837562294018824551148031024081532502783623948027) (846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G032082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((32064848483995878128554636190730460065856779061012730442196762941821205056282027147539167126835883249381419787837562294018824551148031024081532502783623948027 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640) * (80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000 : Int) = (59034113886225931270119012743470579506468911222807236219588659876410019189071256238378152895756462783709255230138599231012277213126251070045723162236023365424756239626340363 : Int) * 846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) / ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2))))) + ((q11EdgeS004G032082P04LogK : Rat) * L2.lo)) = N3.frac (59034113886225931270119012743470579506468911222807236219588659876410019189071256238378152895756462783709255230138599231012277213126251070045723162236023365424756239626340363) (80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2199464290253541499822343683713905763738372709566273564998025339317935289900815204444391756337807856330395569454972018212731488072671829677218072541333028864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (282264583915871159143867439409951239679757831061005107508079918545801695537271284570363608730018674895734098080054742337300540969326218141909652642804405370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((459681439942525601641707996784930052218451911468259445042209055645635625129026366860561997948071961874632984534415248140546220269605368 : Int) * 2199464290253541499822343683713905763738372709566273564998025339317935289900815204444391756337807856330395569454972018212731488072671829677218072541333028864 + (176485163666999515820305574124459082638323407551365025190035107684302433171314540992142947394468599338907209518775414720622575616119173 : Int) * 12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485) * (282264583915871159143867439409951239679757831061005107508079918545801695537271284570363608730018674895734098080054742337300540969326218141909652642804405370880 : Int) = (10688282827998626042896843255584683231012804784362854645276090655211918708559451393485360000125931815315123285777101038503261034159162697805470628669345237079 : Int) * 12139629205856395165496256463613029611570396350293665805558330377876388455247563840189602293097780875188990616250938704333556421280790485 * 2199464290253541499822343683713905763738372709566273564998025339317935289900815204444391756337807856330395569454972018212731488072671829677218072541333028864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) / ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2))))) = N3.frac (10688282827998626042896843255584683231012804784362854645276090655211918708559451393485360000125931815315123285777101038503261034159162697805470628669345237079) (282264583915871159143867439409951239679757831061005107508079918545801695537271284570363608730018674895734098080054742337300540969326218141909652642804405370880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (282264583915871159143867439409951239679757831061005107508079918545801695537271284570363608730018674895734098080054742337300540969326218141909652642804405370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1141944248682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10688282827998626042896843255584683231012804784362854645276090655211918708559451393485360000125931815315123285777101038503261034159162697805470628669345237079 : Int) * 1141944248682 + (1 : Int) * 282264583915871159143867439409951239679757831061005107508079918545801695537271284570363608730018674895734098080054742337300540969326218141909652642804405370880) * (846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640 : Int) = (32064848484737414988064320613449287796101832325443044796646320742607511133583668460930821280765870287376147818420881391293586378771365260417610727837055850757 : Int) * 282264583915871159143867439409951239679757831061005107508079918545801695537271284570363608730018674895734098080054742337300540969326218141909652642804405370880 * 1141944248682 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) / ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2))))) + ((q11EdgeS004G032082P04LogUp - q11EdgeS004G032082P04LogDown) / q11EdgeS004G032082P04LogDown)) = N3.frac (32064848484737414988064320613449287796101832325443044796646320742607511133583668460930821280765870287376147818420881391293586378771365260417610727837055850757) (846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G032082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((32064848484737414988064320613449287796101832325443044796646320742607511133583668460930821280765870287376147818420881391293586378771365260417610727837055850757 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640) * (80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000 : Int) = (59034113886296649735958062862342882630675135243065202077427179096187061711485070885006442999720486458836839578509473170713544848649427116736471362458173267497255415454169077 : Int) * 846793751747613477431602318229853719039273493183015322524239755637405086611813853711090826190056024687202294240164227011901622907978654425728957928413216112640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) / ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2))))) + ((q11EdgeS004G032082P04LogUp - q11EdgeS004G032082P04LogDown) / q11EdgeS004G032082P04LogDown)) + ((q11EdgeS004G032082P04LogK : Rat) * L2.hi)) = N3.frac (59034113886296649735958062862342882630675135243065202077427179096187061711485070885006442999720486458836839578509473170713544848649427116736471362458173267497255415454169077) (80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (803757695003 : Int) * 80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000 ≤ (59034113886225931270119012743470579506468911222807236219588659876410019189071256238378152895756462783709255230138599231012277213126251070045723162236023365424756239626340363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75452703267910848917939674513755725345598384678943804001307399458827188241278322762088813178687956120477020995505546195019955924185063161608217028596018679570206527940722688 rfl
  have hInt114 : (59034113886225931270119012743470579506468911222807236219588659876410019189071256238378152895756462783709255230138599231012277213126251070045723162236023365424756239626340363 : Int) * 1099511627776 < ((803757695003 : Int)+1) * 80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5303841965588056019003600769090126460972955231850961711834972256470995830435492327240985156392765228018681198723982900811116206779087689234159482826445320429793472059277311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) / ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2))))) + ((q11EdgeS004G032082P04LogK : Rat) * L2.lo))) = N3.frac (803757695003) 1099511627776 := root129_rdn_cert (803757695003 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((803757695005 : Int)-1) * 80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000 < (59034113886296649735958062862342882630675135243065202077427179096187061711485070885006442999720486458836839578509473170713544848649427116736471362458173267497255415454169077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72451933522927389807928704808985553963373884550811514578682543357911310953385989893794956025739306127981177989914866203902860263578044016364244155186119458444588177793482751 rfl
  have hInt118 : (59034113886296649735958062862342882630675135243065202077427179096187061711485070885006442999720486458836839578509473170713544848649427116736471362458173267497255415454169077 : Int) * 1099511627776 ≤ (803757695005 : Int) * 80756545233498904936943275282845851806571339910794765713142371715298184071713815089329798335080721348495702194229529095831072130964150850842376511422464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8304611710571515129014570473860297843197455359983251134459828357386873118327825195534842309341415220514524204314662891928211867386106834478132356236344541555411822206517248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) / ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2))))) + ((q11EdgeS004G032082P04LogUp - q11EdgeS004G032082P04LogDown) / q11EdgeS004G032082P04LogDown)) + ((q11EdgeS004G032082P04LogK : Rat) * L2.hi))) = N3.frac (803757695005) 1099511627776 := root129_rup_cert (803757695005 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G032082P04LogPositive.lo = N3.frac (803757695003) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G032082P04LogPositive.hi = N3.frac (803757695005) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (803757695003 : Int) * 1099511627776 = (803757695003 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) / ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2))))) + ((q11EdgeS004G032082P04LogK : Rat) * L2.lo))) = q11EdgeS004G032082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (803757695005 : Int) * 1099511627776 = (803757695005 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P04LogY * q11EdgeS004G032082P04LogP6) / ((1 : Rat) - (q11EdgeS004G032082P04LogY ^ 2))))) + ((q11EdgeS004G032082P04LogUp - q11EdgeS004G032082P04LogDown) / q11EdgeS004G032082P04LogDown)) + ((q11EdgeS004G032082P04LogK : Rat) * L2.hi))) = q11EdgeS004G032082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G032082P04LogValue : QI := ⟨((803757695003 : Rat) / 1099511627776), ((803757695005 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P04LogValue_exact : logI q11EdgeS004G032082P04LogArgument = q11EdgeS004G032082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082P04LogArgument q11EdgeS004G032082P04LogK q11EdgeS004G032082P04LogPositive q11EdgeS004G032082P04LogValue q11EdgeS004G032082P04LogK_exact q11EdgeS004G032082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P04LogArgument = N3.frac (339778152573403927948987697903083684770761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (339778152573403927948987697903083684770761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339778152573403927948987697903083684770760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P04LogPositive.lo = N3.frac (803757695003) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G032082P04LogPositive.hi = N3.frac (803757695005) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082P04LogValue.lo = N3.frac (803757695003) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G032082P04LogValue.hi = N3.frac (803757695005) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (803757695003 : Int) * 1099511627776 = (803757695003 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G032082P04LogPositive.lo = q11EdgeS004G032082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (803757695005 : Int) * 1099511627776 = (803757695005 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082P04LogPositive.hi = q11EdgeS004G032082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082P04AtanMagnitude : Rat := ((434855508037106950819 : Rat) / 388173723612500000000)
def q11EdgeS004G032082P04AtanReduced : Rat := ((388173723612500000000 : Rat) / 434855508037106950819)
def q11EdgeS004G032082P04AtanRatio : Rat := ((248128370338679147543 : Rat) / 2903943202985927803276)
def q11EdgeS004G032082P04AtanDown : Rat := ((11743516027 : Rat) / 137438953472)
def q11EdgeS004G032082P04AtanUp : Rat := ((93948128217 : Rat) / 1099511627776)
def q11EdgeS004G032082P04AtanIndex : Nat := 3
theorem q11EdgeS004G032082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082P04AtanArgument = q11EdgeS004G032082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082P04AtanArgument = N3.frac (434855508037106950819) (388173723612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (0 : Int) * 388173723612500000000 ≤ (434855508037106950819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434855508037106950819 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P04AtanMagnitude = N3.frac (434855508037106950819) (388173723612500000000) := rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (434855508037106950819 : Int) * 388173723612500000000 = (434855508037106950819 : Int) * 388173723612500000000 := rfl
  have hBridge11 : q11EdgeS004G032082P04AtanArgument = q11EdgeS004G032082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082P04AtanMagnitude = q11EdgeS004G032082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G032082P04AtanMagnitude = N3.frac (434855508037106950819) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (1 : Int) * 388173723612500000000 < (434855508037106950819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46681784424606950818 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434855508037106950819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (434855508037106950819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 388173723612500000000 * (434855508037106950819 : Int) = (388173723612500000000 : Int) * 1 * (434855508037106950819 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G032082P04AtanMagnitude) = N3.frac (388173723612500000000) (434855508037106950819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G032082P04AtanReduced = N3.frac (388173723612500000000) (434855508037106950819) := rfl
  have hInt14 : (434855508037106950819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (434855508037106950819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (388173723612500000000 : Int) * 434855508037106950819 = (388173723612500000000 : Int) * 434855508037106950819 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G032082P04AtanMagnitude) = q11EdgeS004G032082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G032082P04AtanIndex_exact : atIdx q11EdgeS004G032082P04AtanReduced = q11EdgeS004G032082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G032082P04AtanReduced = N3.frac (388173723612500000000) (434855508037106950819) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (434855508037106950819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434855508037106950818 rfl
  have hInt12 : (1 : Int) * 434855508037106950819 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2670534280862893049181 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (434855508037106950819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434855508037106950818 rfl
  have hInt24 : (3 : Int) * 434855508037106950819 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1800823264788679147543 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (434855508037106950819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434855508037106950818 rfl
  have hInt36 : (5 : Int) * 434855508037106950819 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 931112248714465245905 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G032082P04AtanIndex]
theorem q11EdgeS004G032082P04AtanRatio_exact : (q11EdgeS004G032082P04AtanReduced - (q11EdgeS004G032082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082P04AtanReduced * ((q11EdgeS004G032082P04AtanIndex : Rat) / 4)) = q11EdgeS004G032082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G032082P04AtanReduced = N3.frac (388173723612500000000) (434855508037106950819) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G032082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G032082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G032082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (434855508037106950819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1739422032148427803276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((388173723612500000000 : Int) * 4 - (3 : Int) * 434855508037106950819) * (1739422032148427803276 : Int) = (248128370338679147543 : Int) * 434855508037106950819 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082P04AtanReduced - ((q11EdgeS004G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (248128370338679147543) (1739422032148427803276) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (434855508037106950819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (434855508037106950819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388173723612500000000 : Int) * (3 : Int) * (434855508037106950819 : Int) = (291130292709375000000 : Int) * 434855508037106950819 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082P04AtanReduced * ((q11EdgeS004G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (291130292709375000000) (434855508037106950819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (434855508037106950819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (434855508037106950819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 434855508037106950819 + (291130292709375000000 : Int) * 1) * (434855508037106950819 : Int) = (725985800746481950819 : Int) * 1 * 434855508037106950819 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082P04AtanReduced * ((q11EdgeS004G032082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (725985800746481950819) (434855508037106950819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1739422032148427803276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (434855508037106950819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2903943202985927803276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (725985800746481950819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (248128370338679147543 : Int) * 434855508037106950819 * (2903943202985927803276 : Int) = (248128370338679147543 : Int) * 1739422032148427803276 * (725985800746481950819 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P04AtanReduced - ((q11EdgeS004G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P04AtanReduced * ((q11EdgeS004G032082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (248128370338679147543) (2903943202985927803276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082P04AtanRatio = N3.frac (248128370338679147543) (2903943202985927803276) := rfl
  have hInt35 : (2903943202985927803276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2903943202985927803276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (248128370338679147543 : Int) * 2903943202985927803276 = (248128370338679147543 : Int) * 2903943202985927803276 := rfl
  have hBridge38 : ((q11EdgeS004G032082P04AtanReduced - ((q11EdgeS004G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P04AtanReduced * ((q11EdgeS004G032082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082P04AtanDown_exact : rdn q11EdgeS004G032082P04AtanRatio = q11EdgeS004G032082P04AtanDown := by
  have hBridge1 : q11EdgeS004G032082P04AtanRatio = N3.frac (248128370338679147543) (2903943202985927803276) := rfl
  have hInt2 : 0 < (2903943202985927803276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (93948128216 : Int) * 2903943202985927803276 ≤ (248128370338679147543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2383606622899128118752 rfl
  have hInt4 : (248128370338679147543 : Int) * 1099511627776 < ((93948128216 : Int)+1) * 2903943202985927803276 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520336580086799684523 rfl
  have hBridge5 : (rdn q11EdgeS004G032082P04AtanRatio) = N3.frac (93948128216) 1099511627776 := root129_rdn_cert (93948128216 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93948128216 : Int) * 137438953472 = (11743516027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082P04AtanRatio) = q11EdgeS004G032082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082P04AtanUp_exact : rup q11EdgeS004G032082P04AtanRatio = q11EdgeS004G032082P04AtanUp := by
  have hBridge1 : q11EdgeS004G032082P04AtanRatio = N3.frac (248128370338679147543) (2903943202985927803276) := rfl
  have hInt2 : 0 < (2903943202985927803276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((93948128217 : Int)-1) * 2903943202985927803276 < (248128370338679147543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2383606622899128118751 rfl
  have hInt4 : (248128370338679147543 : Int) * 1099511627776 ≤ (93948128217 : Int) * 2903943202985927803276 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 520336580086799684524 rfl
  have hBridge5 : (rup q11EdgeS004G032082P04AtanRatio) = N3.frac (93948128217) 1099511627776 := root129_rup_cert (93948128217 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P04AtanUp = N3.frac (93948128217) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93948128217 : Int) * 1099511627776 = (93948128217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082P04AtanRatio) = q11EdgeS004G032082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082P04AtanH0 : Rat := ((8312813736790615619271678767058516001013611656298683240722705625127884084462224113899573823780464327786370980034717 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G032082P04AtanH1 : Rat := ((146407722490465274920802659780574163030877319320247619622581844687640064486802946560714389467 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G032082P04AtanH2 : Rat := ((4646590293744392407811507310884995462912383350513075738174756625833197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G032082P04AtanH3 : Rat := ((35124989798666899053781321782808671665754773455 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G032082P04AtanH4 : Rat := ((206542933728176736620063 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G032082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P04AtanP1 : Rat := ((137910168676405864729 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G032082P04AtanP2 : Rat := ((19019214624354717339448222783786246243441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G032082P04AtanP3 : Rat := ((2622943096937524274328912917033234251311492699079637449492489 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G032082P04AtanP4 : Rat := ((361730524927268351795765846111299954994124825450817367495333024187931084235520481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G032082P04AtanP5 : Rat := ((49886317708124414689541208854121100631350381726992683562225425302237750497010979139936578848195014649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G032082P04AtanP6 : Rat := ((6879830489772210862245816102791039927666211498667473923868073382866411828174789434711609973255603281037290736483667415121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G032082P04AtanH6_exact : hsum (-q11EdgeS004G032082P04AtanDown ^ 2) 6 0 = q11EdgeS004G032082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge8 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (-137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082P04AtanH5_exact : hsum (-q11EdgeS004G032082P04AtanDown ^ 2) 5 1 = q11EdgeS004G032082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge8 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (-137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-137910168676405864729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH6)) = q11EdgeS004G032082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P04AtanDown ^ 2) 5 0 q11EdgeS004G032082P04AtanH6 q11EdgeS004G032082P04AtanH5 q11EdgeS004G032082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f72c3cbb9af4ba51 : q11EdgeS004G032082P04AtanH4 = N3.frac (206542933728176736620063) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanH4_exact : hsum (-q11EdgeS004G032082P04AtanDown ^ 2) 4 2 = q11EdgeS004G032082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge8 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (-137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P04AtanH4 = N3.frac (206542933728176736620063) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f72c3cbb9af4ba51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-137910168676405864729 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-137910168676405864729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH5) = N3.frac (-137910168676405864729) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-137910168676405864729 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206542933728176736620063 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH5)) = N3.frac (206542933728176736620063) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206542933728176736620063 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206542933728176736620063 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH5)) = q11EdgeS004G032082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P04AtanDown ^ 2) 4 1 q11EdgeS004G032082P04AtanH5 q11EdgeS004G032082P04AtanH4 q11EdgeS004G032082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_da700ab0974b3c64 : q11EdgeS004G032082P04AtanH3 = N3.frac (35124989798666899053781321782808671665754773455) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanH3_exact : hsum (-q11EdgeS004G032082P04AtanDown ^ 2) 3 3 = q11EdgeS004G032082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge8 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (-137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P04AtanH3 = N3.frac (35124989798666899053781321782808671665754773455) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_da700ab0974b3c64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P04AtanH4 = N3.frac (206542933728176736620063) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f72c3cbb9af4ba51
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-137910168676405864729 : Int) * (206542933728176736620063 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-28484370829372571773036565866618994245457927 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH4) = N3.frac (-28484370829372571773036565866618994245457927) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-28484370829372571773036565866618994245457927 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35124989798666899053781321782808671665754773455 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH4)) = N3.frac (35124989798666899053781321782808671665754773455) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35124989798666899053781321782808671665754773455 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35124989798666899053781321782808671665754773455 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH4)) = q11EdgeS004G032082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P04AtanDown ^ 2) 3 2 q11EdgeS004G032082P04AtanH4 q11EdgeS004G032082P04AtanH3 q11EdgeS004G032082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_662f0889ec6c008c : q11EdgeS004G032082P04AtanH2 = N3.frac (4646590293744392407811507310884995462912383350513075738174756625833197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanH2_exact : hsum (-q11EdgeS004G032082P04AtanDown ^ 2) 2 4 = q11EdgeS004G032082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge8 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (-137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P04AtanH2 = N3.frac (4646590293744392407811507310884995462912383350513075738174756625833197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_662f0889ec6c008c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P04AtanH3 = N3.frac (35124989798666899053781321782808671665754773455) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_da700ab0974b3c64
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-137910168676405864729 : Int) * (35124989798666899053781321782808671665754773455 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-4844093267891187322910610588231110259050384138415688835288769968695 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH3) = N3.frac (-4844093267891187322910610588231110259050384138415688835288769968695) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-4844093267891187322910610588231110259050384138415688835288769968695 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4646590293744392407811507310884995462912383350513075738174756625833197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH3)) = N3.frac (4646590293744392407811507310884995462912383350513075738174756625833197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4646590293744392407811507310884995462912383350513075738174756625833197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4646590293744392407811507310884995462912383350513075738174756625833197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH3)) = q11EdgeS004G032082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P04AtanDown ^ 2) 2 3 q11EdgeS004G032082P04AtanH3 q11EdgeS004G032082P04AtanH2 q11EdgeS004G032082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e06a975d6d99b605 : q11EdgeS004G032082P04AtanH1 = N3.frac (146407722490465274920802659780574163030877319320247619622581844687640064486802946560714389467) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanH1_exact : hsum (-q11EdgeS004G032082P04AtanDown ^ 2) 1 5 = q11EdgeS004G032082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge8 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (-137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P04AtanH1 = N3.frac (146407722490465274920802659780574163030877319320247619622581844687640064486802946560714389467) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e06a975d6d99b605
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P04AtanH2 = N3.frac (4646590293744392407811507310884995462912383350513075738174756625833197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_662f0889ec6c008c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-137910168676405864729 : Int) * (4646590293744392407811507310884995462912383350513075738174756625833197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-640812051180439431700763351477822970025555347512153470214544000129335589862921916899608613 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH2) = N3.frac (-640812051180439431700763351477822970025555347512153470214544000129335589862921916899608613) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-640812051180439431700763351477822970025555347512153470214544000129335589862921916899608613 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146407722490465274920802659780574163030877319320247619622581844687640064486802946560714389467 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH2)) = N3.frac (146407722490465274920802659780574163030877319320247619622581844687640064486802946560714389467) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146407722490465274920802659780574163030877319320247619622581844687640064486802946560714389467 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146407722490465274920802659780574163030877319320247619622581844687640064486802946560714389467 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH2)) = q11EdgeS004G032082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P04AtanDown ^ 2) 1 4 q11EdgeS004G032082P04AtanH2 q11EdgeS004G032082P04AtanH1 q11EdgeS004G032082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b682d6a3452999a7 : q11EdgeS004G032082P04AtanH0 = N3.frac (8312813736790615619271678767058516001013611656298683240722705625127884084462224113899573823780464327786370980034717) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanH0_exact : hsum (-q11EdgeS004G032082P04AtanDown ^ 2) 0 6 = q11EdgeS004G032082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge8 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (-137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P04AtanH0 = N3.frac (8312813736790615619271678767058516001013611656298683240722705625127884084462224113899573823780464327786370980034717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b682d6a3452999a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P04AtanH1 = N3.frac (146407722490465274920802659780574163030877319320247619622581844687640064486802946560714389467) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e06a975d6d99b605
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-137910168676405864729 : Int) * (146407722490465274920802659780574163030877319320247619622581844687640064486802946560714389467 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-20191113704188486596660707245538066039690136435860991726075908423838690088424980860584414328436593563419424409443 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH1) = N3.frac (-20191113704188486596660707245538066039690136435860991726075908423838690088424980860584414328436593563419424409443) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-20191113704188486596660707245538066039690136435860991726075908423838690088424980860584414328436593563419424409443 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8312813736790615619271678767058516001013611656298683240722705625127884084462224113899573823780464327786370980034717 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH1)) = N3.frac (8312813736790615619271678767058516001013611656298683240722705625127884084462224113899573823780464327786370980034717) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8312813736790615619271678767058516001013611656298683240722705625127884084462224113899573823780464327786370980034717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8312813736790615619271678767058516001013611656298683240722705625127884084462224113899573823780464327786370980034717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P04AtanDown ^ 2)) * q11EdgeS004G032082P04AtanH1)) = q11EdgeS004G032082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P04AtanDown ^ 2) 0 5 q11EdgeS004G032082P04AtanH1 q11EdgeS004G032082P04AtanH0 q11EdgeS004G032082P04AtanH1_exact hBridge33
theorem q11EdgeS004G032082P04AtanP0_exact : (q11EdgeS004G032082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G032082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58daf1ae99b31f68 : q11EdgeS004G032082P04AtanP1 = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanP1_exact : (q11EdgeS004G032082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G032082P04AtanP1 = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_58daf1ae99b31f68
  have hBridge2 : q11EdgeS004G032082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge10 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (137910168676405864729 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P04AtanP0 * (q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137910168676405864729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (137910168676405864729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P04AtanP0 * (q11EdgeS004G032082P04AtanDown ^ 2)) = q11EdgeS004G032082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04AtanDown ^ 2) 0 q11EdgeS004G032082P04AtanP0 q11EdgeS004G032082P04AtanP1 q11EdgeS004G032082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca55358c2720df87 : q11EdgeS004G032082P04AtanP2 = N3.frac (19019214624354717339448222783786246243441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanP2_exact : (q11EdgeS004G032082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G032082P04AtanP2 = N3.frac (19019214624354717339448222783786246243441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ca55358c2720df87
  have hBridge2 : q11EdgeS004G032082P04AtanP1 = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_58daf1ae99b31f68
  have hBridge3 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge10 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137910168676405864729 : Int) * (137910168676405864729 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (19019214624354717339448222783786246243441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P04AtanP1 * (q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (19019214624354717339448222783786246243441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19019214624354717339448222783786246243441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (19019214624354717339448222783786246243441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P04AtanP1 * (q11EdgeS004G032082P04AtanDown ^ 2)) = q11EdgeS004G032082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04AtanDown ^ 2) 1 q11EdgeS004G032082P04AtanP1 q11EdgeS004G032082P04AtanP2 q11EdgeS004G032082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0ad5c7a27522610d : q11EdgeS004G032082P04AtanP3 = N3.frac (2622943096937524274328912917033234251311492699079637449492489) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanP3_exact : (q11EdgeS004G032082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G032082P04AtanP3 = N3.frac (2622943096937524274328912917033234251311492699079637449492489) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0ad5c7a27522610d
  have hBridge2 : q11EdgeS004G032082P04AtanP2 = N3.frac (19019214624354717339448222783786246243441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ca55358c2720df87
  have hBridge3 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge10 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19019214624354717339448222783786246243441 : Int) * (137910168676405864729 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2622943096937524274328912917033234251311492699079637449492489 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P04AtanP2 * (q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (2622943096937524274328912917033234251311492699079637449492489) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2622943096937524274328912917033234251311492699079637449492489 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2622943096937524274328912917033234251311492699079637449492489 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P04AtanP2 * (q11EdgeS004G032082P04AtanDown ^ 2)) = q11EdgeS004G032082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04AtanDown ^ 2) 2 q11EdgeS004G032082P04AtanP2 q11EdgeS004G032082P04AtanP3 q11EdgeS004G032082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_991d476473102d74 : q11EdgeS004G032082P04AtanP4 = N3.frac (361730524927268351795765846111299954994124825450817367495333024187931084235520481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanP4_exact : (q11EdgeS004G032082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G032082P04AtanP4 = N3.frac (361730524927268351795765846111299954994124825450817367495333024187931084235520481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_991d476473102d74
  have hBridge2 : q11EdgeS004G032082P04AtanP3 = N3.frac (2622943096937524274328912917033234251311492699079637449492489) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0ad5c7a27522610d
  have hBridge3 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge10 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2622943096937524274328912917033234251311492699079637449492489 : Int) * (137910168676405864729 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (361730524927268351795765846111299954994124825450817367495333024187931084235520481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P04AtanP3 * (q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (361730524927268351795765846111299954994124825450817367495333024187931084235520481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (361730524927268351795765846111299954994124825450817367495333024187931084235520481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (361730524927268351795765846111299954994124825450817367495333024187931084235520481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P04AtanP3 * (q11EdgeS004G032082P04AtanDown ^ 2)) = q11EdgeS004G032082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04AtanDown ^ 2) 3 q11EdgeS004G032082P04AtanP3 q11EdgeS004G032082P04AtanP4 q11EdgeS004G032082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_409e1d8e55c2dcbc : q11EdgeS004G032082P04AtanP5 = N3.frac (49886317708124414689541208854121100631350381726992683562225425302237750497010979139936578848195014649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanP5_exact : (q11EdgeS004G032082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G032082P04AtanP5 = N3.frac (49886317708124414689541208854121100631350381726992683562225425302237750497010979139936578848195014649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_409e1d8e55c2dcbc
  have hBridge2 : q11EdgeS004G032082P04AtanP4 = N3.frac (361730524927268351795765846111299954994124825450817367495333024187931084235520481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_991d476473102d74
  have hBridge3 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge10 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (361730524927268351795765846111299954994124825450817367495333024187931084235520481 : Int) * (137910168676405864729 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (49886317708124414689541208854121100631350381726992683562225425302237750497010979139936578848195014649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P04AtanP4 * (q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (49886317708124414689541208854121100631350381726992683562225425302237750497010979139936578848195014649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49886317708124414689541208854121100631350381726992683562225425302237750497010979139936578848195014649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (49886317708124414689541208854121100631350381726992683562225425302237750497010979139936578848195014649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P04AtanP4 * (q11EdgeS004G032082P04AtanDown ^ 2)) = q11EdgeS004G032082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04AtanDown ^ 2) 4 q11EdgeS004G032082P04AtanP4 q11EdgeS004G032082P04AtanP5 q11EdgeS004G032082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6c0510c4901ef351 : q11EdgeS004G032082P04AtanP6 = N3.frac (6879830489772210862245816102791039927666211498667473923868073382866411828174789434711609973255603281037290736483667415121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanP6_exact : (q11EdgeS004G032082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G032082P04AtanP6 = N3.frac (6879830489772210862245816102791039927666211498667473923868073382866411828174789434711609973255603281037290736483667415121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6c0510c4901ef351
  have hBridge2 : q11EdgeS004G032082P04AtanP5 = N3.frac (49886317708124414689541208854121100631350381726992683562225425302237750497010979139936578848195014649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_409e1d8e55c2dcbc
  have hBridge3 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11743516027 : Int) * (11743516027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (137910168676405864729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P04AtanDown ^ 2) = (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanDown) := pow_two q11EdgeS004G032082P04AtanDown
  have hBridge10 : (q11EdgeS004G032082P04AtanDown ^ 2) = N3.frac (137910168676405864729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49886317708124414689541208854121100631350381726992683562225425302237750497010979139936578848195014649 : Int) * (137910168676405864729 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (6879830489772210862245816102791039927666211498667473923868073382866411828174789434711609973255603281037290736483667415121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P04AtanP5 * (q11EdgeS004G032082P04AtanDown ^ 2)) = N3.frac (6879830489772210862245816102791039927666211498667473923868073382866411828174789434711609973255603281037290736483667415121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6879830489772210862245816102791039927666211498667473923868073382866411828174789434711609973255603281037290736483667415121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (6879830489772210862245816102791039927666211498667473923868073382866411828174789434711609973255603281037290736483667415121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P04AtanP5 * (q11EdgeS004G032082P04AtanDown ^ 2)) = q11EdgeS004G032082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P04AtanDown ^ 2) 5 q11EdgeS004G032082P04AtanP5 q11EdgeS004G032082P04AtanP6 q11EdgeS004G032082P04AtanP5_exact hBridge19
def q11EdgeS004G032082P04AtanSeries : QI := ⟨((23972273600564686435000047085027806725127010110221691951834633260489526423303409440111966127566421735953941483387419489654884306210869978759634419773 : Rat) / (45045 * 2 ^ 481)), ((23972273600821031101508595961483643373097021902234282932114941095375143579483407138773573731801700471670343772922586536629102945596466548503794089923 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G032082P04AtanShifted : QI := ⟨((19545502547700415024974492653225211887110675977736152758650146494600702295729613945199990875043654952858792898089791179687899997769203330872688780189319048049854893 : Rat) / (4295825958251953125 * 2 ^ 481)), ((19545502547724861957461006478007946222828371203112726066904884257200485659754815661542369238098459890262761772674004154108066723653671799767724579051675909319161427 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G032082P04AtanPositive : QI := ⟨((22584789471668114641682303367860185259391230279702191328335347026537284975197181342209608566578488675142487521011939502511551863956443729123138067131073802384574893 : Rat) / (4295825958251953125 * 2 ^ 481)), ((22584789471692561574302922077218748023437042920712951549357920027914556690558338416338475338651940179279167413598180938236282497571361646916799672863389103301195347 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G032082P04AtanValue : QI := ⟨((462925692705 : Rat) / 549755813888), ((231462846353 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_04614ed9da43d5f8 : q11EdgeS004G032082P04AtanSeries.lo = N3.frac (23972273600564686435000047085027806725127010110221691951834633260489526423303409440111966127566421735953941483387419489654884306210869978759634419773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3025583c549de950 : q11EdgeS004G032082P04AtanSeries.hi = N3.frac (23972273600821031101508595961483643373097021902234282932114941095375143579483407138773573731801700471670343772922586536629102945596466548503794089923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanSeries_exact : atser q11EdgeS004G032082P04AtanRatio = q11EdgeS004G032082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082P04AtanRatio q11EdgeS004G032082P04AtanDown q11EdgeS004G032082P04AtanUp q11EdgeS004G032082P04AtanH0 q11EdgeS004G032082P04AtanP6 q11EdgeS004G032082P04AtanSeries
    q11EdgeS004G032082P04AtanDown_exact q11EdgeS004G032082P04AtanUp_exact q11EdgeS004G032082P04AtanH0_exact q11EdgeS004G032082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P04AtanDown = N3.frac (11743516027) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G032082P04AtanUp = N3.frac (93948128217) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082P04AtanH0 = N3.frac (8312813736790615619271678767058516001013611656298683240722705625127884084462224113899573823780464327786370980034717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b682d6a3452999a7
  have hBridge7 : q11EdgeS004G032082P04AtanP6 = N3.frac (6879830489772210862245816102791039927666211498667473923868073382866411828174789434711609973255603281037290736483667415121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6c0510c4901ef351
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (11743516027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11743516027 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G032082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11743516027 : Int) * (8312813736790615619271678767058516001013611656298683240722705625127884084462224113899573823780464327786370980034717 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (97621661347466354068113489668147282304739296730897602136423392571492360670480350557645518668035556562861029036205396105909359 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanH0) = N3.frac (97621661347466354068113489668147282304739296730897602136423392571492360670480350557645518668035556562861029036205396105909359) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11743516027 : Int) * (6879830489772210862245816102791039927666211498667473923868073382866411828174789434711609973255603281037290736483667415121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (80793399619683217840007230616821256822545075440973169168549297605303814504153009883886061843900218498415208948554581913211125644267 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanP6) = N3.frac (80793399619683217840007230616821256822545075440973169168549297605303814504153009883886061843900218498415208948554581913211125644267) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (80793399619683217840007230616821256822545075440973169168549297605303814504153009883886061843900218498415208948554581913211125644267 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (80793399619683217840007230616821256822545075440973169168549297605303814504153009883886061843900218498415208948554581913211125644267 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanP6) / (13 : Rat)) = N3.frac (80793399619683217840007230616821256822545075440973169168549297605303814504153009883886061843900218498415208948554581913211125644267) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((97621661347466354068113489668147282304739296730897602136423392571492360670480350557645518668035556562861029036205396105909359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (80793399619683217840007230616821256822545075440973169168549297605303814504153009883886061843900218498415208948554581913211125644267 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (23972273600564686435000047085027806725127010110221691951834633260489526423303409440111966127566421735953941483387419489654884306210869978759634419773 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanH0) - ((q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanP6) / (13 : Rat))) = N3.frac (23972273600564686435000047085027806725127010110221691951834633260489526423303409440111966127566421735953941483387419489654884306210869978759634419773) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((97621661347466354068113489668147282304739296730897602136423392571492360670480350557645518668035556562861029036205396105909359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (80793399619683217840007230616821256822545075440973169168549297605303814504153009883886061843900218498415208948554581913211125644267 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (23972273600565246333259411489727437975235184681531472189207439204551864469935814195546479907924917066362519711901613507052897789463528531860349190083 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanH0) + ((q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanP6) / (13 : Rat))) = N3.frac (23972273600565246333259411489727437975235184681531472189207439204551864469935814195546479907924917066362519711901613507052897789463528531860349190083) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((93948128217 : Int) * 137438953472 - (11743516027 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G032082P04AtanUp - q11EdgeS004G032082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((23972273600565246333259411489727437975235184681531472189207439204551864469935814195546479907924917066362519711901613507052897789463528531860349190083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (23972273600821031101508595961483643373097021902234282932114941095375143579483407138773573731801700471670343772922586536629102945596466548503794089923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanH0) + ((q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P04AtanUp - q11EdgeS004G032082P04AtanDown)) = N3.frac (23972273600821031101508595961483643373097021902234282932114941095375143579483407138773573731801700471670343772922586536629102945596466548503794089923) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G032082P04AtanSeries.lo = N3.frac (23972273600564686435000047085027806725127010110221691951834633260489526423303409440111966127566421735953941483387419489654884306210869978759634419773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_04614ed9da43d5f8
  have hBridge52 : q11EdgeS004G032082P04AtanSeries.hi = N3.frac (23972273600821031101508595961483643373097021902234282932114941095375143579483407138773573731801700471670343772922586536629102945596466548503794089923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3025583c549de950
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (23972273600564686435000047085027806725127010110221691951834633260489526423303409440111966127566421735953941483387419489654884306210869978759634419773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (23972273600564686435000047085027806725127010110221691951834633260489526423303409440111966127566421735953941483387419489654884306210869978759634419773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanH0) - ((q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanP6) / (13 : Rat))) = q11EdgeS004G032082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (23972273600821031101508595961483643373097021902234282932114941095375143579483407138773573731801700471670343772922586536629102945596466548503794089923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (23972273600821031101508595961483643373097021902234282932114941095375143579483407138773573731801700471670343772922586536629102945596466548503794089923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanH0) + ((q11EdgeS004G032082P04AtanDown * q11EdgeS004G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P04AtanUp - q11EdgeS004G032082P04AtanDown)) = q11EdgeS004G032082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_53858fa06a819f7f : q11EdgeS004G032082P04AtanShifted.lo = N3.frac (19545502547700415024974492653225211887110675977736152758650146494600702295729613945199990875043654952858792898089791179687899997769203330872688780189319048049854893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_667938c88d2cf987 : q11EdgeS004G032082P04AtanShifted.hi = N3.frac (19545502547724861957461006478007946222828371203112726066904884257200485659754815661542369238098459890262761772674004154108066723653671799767724579051675909319161427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanShifted_exact : atanS q11EdgeS004G032082P04AtanReduced = q11EdgeS004G032082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082P04AtanReduced q11EdgeS004G032082P04AtanRatio q11EdgeS004G032082P04AtanIndex q11EdgeS004G032082P04AtanSeries q11EdgeS004G032082P04AtanShifted
    q11EdgeS004G032082P04AtanIndex_exact q11EdgeS004G032082P04AtanRatio_exact q11EdgeS004G032082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082P04AtanSeries.lo = N3.frac (23972273600564686435000047085027806725127010110221691951834633260489526423303409440111966127566421735953941483387419489654884306210869978759634419773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_04614ed9da43d5f8
  have hBridge9 : q11EdgeS004G032082P04AtanSeries.hi = N3.frac (23972273600821031101508595961483643373097021902234282932114941095375143579483407138773573731801700471670343772922586536629102945596466548503794089923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3025583c549de950
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (23972273600564686435000047085027806725127010110221691951834633260489526423303409440111966127566421735953941483387419489654884306210869978759634419773 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (19545502547700415024974492653225211887110675977736152758650146494600702295729613945199990875043654952858792898089791179687899997769203330872688780189319048049854893 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G032082P04AtanSeries.lo) = N3.frac (19545502547700415024974492653225211887110675977736152758650146494600702295729613945199990875043654952858792898089791179687899997769203330872688780189319048049854893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (23972273600821031101508595961483643373097021902234282932114941095375143579483407138773573731801700471670343772922586536629102945596466548503794089923 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (19545502547724861957461006478007946222828371203112726066904884257200485659754815661542369238098459890262761772674004154108066723653671799767724579051675909319161427 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G032082P04AtanSeries.hi) = N3.frac (19545502547724861957461006478007946222828371203112726066904884257200485659754815661542369238098459890262761772674004154108066723653671799767724579051675909319161427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082P04AtanShifted.lo = N3.frac (19545502547700415024974492653225211887110675977736152758650146494600702295729613945199990875043654952858792898089791179687899997769203330872688780189319048049854893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_53858fa06a819f7f
  have hBridge21 : q11EdgeS004G032082P04AtanShifted.hi = N3.frac (19545502547724861957461006478007946222828371203112726066904884257200485659754815661542369238098459890262761772674004154108066723653671799767724579051675909319161427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_667938c88d2cf987
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (19545502547700415024974492653225211887110675977736152758650146494600702295729613945199990875043654952858792898089791179687899997769203330872688780189319048049854893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (19545502547700415024974492653225211887110675977736152758650146494600702295729613945199990875043654952858792898089791179687899997769203330872688780189319048049854893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G032082P04AtanSeries.lo) = q11EdgeS004G032082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (19545502547724861957461006478007946222828371203112726066904884257200485659754815661542369238098459890262761772674004154108066723653671799767724579051675909319161427 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (19545502547724861957461006478007946222828371203112726066904884257200485659754815661542369238098459890262761772674004154108066723653671799767724579051675909319161427 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G032082P04AtanSeries.hi) = q11EdgeS004G032082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7b06106d9bd9bb8f : q11EdgeS004G032082P04AtanPositive.lo = N3.frac (22584789471668114641682303367860185259391230279702191328335347026537284975197181342209608566578488675142487521011939502511551863956443729123138067131073802384574893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a56eded3afd9b154 : q11EdgeS004G032082P04AtanPositive.hi = N3.frac (22584789471692561574302922077218748023437042920712951549357920027914556690558338416338475338651940179279167413598180938236282497571361646916799672863389103301195347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P04AtanPositive_exact : atanP q11EdgeS004G032082P04AtanMagnitude = q11EdgeS004G032082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082P04AtanMagnitude q11EdgeS004G032082P04AtanReduced q11EdgeS004G032082P04AtanShifted q11EdgeS004G032082P04AtanPositive
    q11EdgeS004G032082P04AtanReduced_exact q11EdgeS004G032082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P04AtanMagnitude = N3.frac (434855508037106950819) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (1 : Int) * 388173723612500000000 < (434855508037106950819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46681784424606950818 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G032082P04AtanShifted.lo = N3.frac (19545502547700415024974492653225211887110675977736152758650146494600702295729613945199990875043654952858792898089791179687899997769203330872688780189319048049854893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_53858fa06a819f7f
  have hBridge24 : q11EdgeS004G032082P04AtanShifted.hi = N3.frac (19545502547724861957461006478007946222828371203112726066904884257200485659754815661542369238098459890262761772674004154108066723653671799767724579051675909319161427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_667938c88d2cf987
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (19545502547724861957461006478007946222828371203112726066904884257200485659754815661542369238098459890262761772674004154108066723653671799767724579051675909319161427 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (22584789471668114641682303367860185259391230279702191328335347026537284975197181342209608566578488675142487521011939502511551863956443729123138067131073802384574893 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082P04AtanShifted.hi) = N3.frac (22584789471668114641682303367860185259391230279702191328335347026537284975197181342209608566578488675142487521011939502511551863956443729123138067131073802384574893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (19545502547700415024974492653225211887110675977736152758650146494600702295729613945199990875043654952858792898089791179687899997769203330872688780189319048049854893 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (22584789471692561574302922077218748023437042920712951549357920027914556690558338416338475338651940179279167413598180938236282497571361646916799672863389103301195347 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082P04AtanShifted.lo) = N3.frac (22584789471692561574302922077218748023437042920712951549357920027914556690558338416338475338651940179279167413598180938236282497571361646916799672863389103301195347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G032082P04AtanPositive.lo = N3.frac (22584789471668114641682303367860185259391230279702191328335347026537284975197181342209608566578488675142487521011939502511551863956443729123138067131073802384574893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7b06106d9bd9bb8f
  have hBridge46 : q11EdgeS004G032082P04AtanPositive.hi = N3.frac (22584789471692561574302922077218748023437042920712951549357920027914556690558338416338475338651940179279167413598180938236282497571361646916799672863389103301195347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a56eded3afd9b154
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (22584789471668114641682303367860185259391230279702191328335347026537284975197181342209608566578488675142487521011939502511551863956443729123138067131073802384574893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (22584789471668114641682303367860185259391230279702191328335347026537284975197181342209608566578488675142487521011939502511551863956443729123138067131073802384574893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082P04AtanShifted.hi) = q11EdgeS004G032082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (22584789471692561574302922077218748023437042920712951549357920027914556690558338416338475338651940179279167413598180938236282497571361646916799672863389103301195347 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (22584789471692561574302922077218748023437042920712951549357920027914556690558338416338475338651940179279167413598180938236282497571361646916799672863389103301195347 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082P04AtanShifted.lo) = q11EdgeS004G032082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G032082P04AtanValue_exact : atanI q11EdgeS004G032082P04AtanArgument = q11EdgeS004G032082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082P04AtanArgument q11EdgeS004G032082P04AtanMagnitude q11EdgeS004G032082P04AtanPositive q11EdgeS004G032082P04AtanValue
    q11EdgeS004G032082P04AtanMagnitude_exact q11EdgeS004G032082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P04AtanArgument = N3.frac (434855508037106950819) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (0 : Int) * 388173723612500000000 ≤ (434855508037106950819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434855508037106950819 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P04AtanPositive.lo = N3.frac (22584789471668114641682303367860185259391230279702191328335347026537284975197181342209608566578488675142487521011939502511551863956443729123138067131073802384574893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7b06106d9bd9bb8f
  have hBridge10 : q11EdgeS004G032082P04AtanPositive.hi = N3.frac (22584789471692561574302922077218748023437042920712951549357920027914556690558338416338475338651940179279167413598180938236282497571361646916799672863389103301195347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a56eded3afd9b154
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (925851385410 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (22584789471668114641682303367860185259391230279702191328335347026537284975197181342209608566578488675142487521011939502511551863956443729123138067131073802384574893 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16297650503008490636849827535957693903467199025970611039346778070508177615840575156607936255684137341598384184571643036572936854836229900895878810653690956211027968 rfl
  have hInt13 : (22584789471668114641682303367860185259391230279702191328335347026537284975197181342209608566578488675142487521011939502511551863956443729123138067131073802384574893 : Int) * 1099511627776 < ((925851385410 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10523326412157195028773655590879688650099848729527059227844293486789504187888738189934267344721554919314397361518246743152224519155458028566905189346309043788972031 rfl
  have hBridge14 : (rdn q11EdgeS004G032082P04AtanPositive.lo) = N3.frac (925851385410) 1099511627776 := root129_rdn_cert (925851385410 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((925851385412 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (22584789471692561574302922077218748023437042920712951549357920027914556690558338416338475338651940179279167413598180938236282497571361646916799672863389103301195347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16356360267669475558299933948993575704358655818231716756269620159800054110359063562785174603194951366432758093919610481918038430781968585485023846758311186527158271 rfl
  have hInt17 : (22584789471692561574302922077218748023437042920712951549357920027914556690558338416338475338651940179279167413598180938236282497571361646916799672863389103301195347 : Int) * 1099511627776 ≤ (925851385412 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10464616647496210107323549177843806849208391937265953510921451397497627693370249783757028997210740894480023452170279297807122943209719343977760153241688813472841728 rfl
  have hBridge18 : (rup q11EdgeS004G032082P04AtanPositive.hi) = N3.frac (925851385412) 1099511627776 := root129_rup_cert (925851385412 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082P04AtanValue.lo = N3.frac (462925692705) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G032082P04AtanValue.hi = N3.frac (231462846353) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (925851385410 : Int) * 549755813888 = (462925692705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082P04AtanPositive.lo) = q11EdgeS004G032082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (925851385412 : Int) * 274877906944 = (231462846353 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082P04AtanPositive.hi) = q11EdgeS004G032082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082P04 : EV := ⟨⟨((17314353595 : Rat) / 137438953472), ((34628707191 : Rat) / 274877906944)⟩, ⟨((803757695003 : Rat) / 2199023255552), ((803757695005 : Rat) / 2199023255552)⟩, ⟨((462925692705 : Rat) / 549755813888), ((231462846353 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G032082P04AtU_exact : edge q11EdgeS004G032082P04U q11EdgeS004G032082Y = q11EdgeS004G032082P04 := by
  refine q11Edge082_exact q11EdgeS004G032082P04U q11EdgeS004G032082Y q11EdgeS004G032082P04LogArgument q11EdgeS004G032082P04AtanArgument q11EdgeS004G032082P04LogValue q11EdgeS004G032082P04AtanValue q11EdgeS004G032082P04
    q11EdgeS004G032082P04LogArgument_exact q11EdgeS004G032082P04AtanArgument_exact q11EdgeS004G032082P04LogValue_exact q11EdgeS004G032082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P04U = N3.frac (434855508037106950819) (404445669809923405000) := rfl
  have hBridge5 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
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
  have hInt17 : 0 < (404445669809923405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404445669809923404999 rfl
  have hInt18 : (0 : Int) * 404445669809923405000 ≤ (434855508037106950819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434855508037106950819 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082P04LogValue.lo = N3.frac (803757695003) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G032082P04LogValue.hi = N3.frac (803757695005) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (803757695003 : Int) * (2199023255552 : Int) = (803757695003 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.lo) = N3.frac (803757695003) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (803757695005 : Int) * (2199023255552 : Int) = (803757695005 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.hi) = N3.frac (803757695005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082P04AtanValue.lo = N3.frac (462925692705) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G032082P04AtanValue.hi = N3.frac (231462846353) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((803757695003 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1395265560549 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1395265560549) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (434855508037106950819 : Int) * (-1395265560549 : Int) * (889385433519327007098860994560000 : Int) = (-606738914179214204426736209639631 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.lo) - (1 : Rat))) = N3.frac (-606738914179214204426736209639631) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (462925692705 : Int) * (1389664739873948448591970304 : Int) = (1123097436832473609355078125 : Int) * 80889133961984681 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082P04AtanValue.lo) = N3.frac (1123097436832473609355078125) (1389664739873948448591970304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-606738914179214204426736209639631 : Int) * 1389664739873948448591970304 + (1123097436832473609355078125 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (112043445393568905560513790360369 : Int) * 889385433519327007098860994560000 * 1389664739873948448591970304 := rfl
  have hBridge57 : ((q11EdgeS004G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P04AtanValue.lo)) = N3.frac (112043445393568905560513790360369) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((803757695005 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1395265560547 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1395265560547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (434855508037106950819 : Int) * (-1395265560547 : Int) * (889385433519327007098860994560000 : Int) = (-606738914178344493410661995737993 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.hi) - (1 : Rat))) = N3.frac (-606738914178344493410661995737993) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (694832369936974224295985152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (231462846353 : Int) * (694832369936974224295985152 : Int) = (561548718417449847563828125 : Int) * 80889133961984681 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082P04AtanValue.hi) = N3.frac (561548718417449847563828125) (694832369936974224295985152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (694832369936974224295985152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-606738914178344493410661995737993 : Int) * 694832369936974224295985152 + (561548718417449847563828125 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (112043445395991311471038004262007 : Int) * 889385433519327007098860994560000 * 694832369936974224295985152 := rfl
  have hBridge77 : ((q11EdgeS004G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P04AtanValue.hi)) = N3.frac (112043445395991311471038004262007) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (138514828760 : Int) * 889385433519327007098860994560000 ≤ (112043445393568905560513790360369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 746371776117300257503245284409344 rfl
  have hInt80 : (112043445393568905560513790360369 : Int) * 1099511627776 < ((138514828760 : Int)+1) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143013657402026749595615710150655 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P04AtanValue.lo))) = N3.frac (138514828760) 1099511627776 := root129_rdn_cert (138514828760 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((138514828764 : Int)-1) * 889385433519327007098860994560000 < (112043445395991311471038004262007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741678941374001072659467633426431 rfl
  have hInt84 : (112043445395991311471038004262007 : Int) * 1099511627776 ≤ (138514828764 : Int) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147706492145325934439393361133568 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P04AtanValue.hi))) = N3.frac (138514828764) 1099511627776 := root129_rup_cert (138514828764 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082P04.g.lo = N3.frac (17314353595) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (138514828760 : Int) * 137438953472 = (17314353595 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P04AtanValue.lo))) = q11EdgeS004G032082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082P04.g.hi = N3.frac (34628707191) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (138514828764 : Int) * 274877906944 = (34628707191 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P04AtanValue.hi))) = q11EdgeS004G032082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082P04.l.lo = N3.frac (803757695003) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (803757695003 : Int) * 2199023255552 = (803757695003 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.lo) = q11EdgeS004G032082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082P04.l.hi = N3.frac (803757695005) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (803757695005 : Int) * 2199023255552 = (803757695005 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P04LogValue.hi) = q11EdgeS004G032082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082P04.a.lo = N3.frac (462925692705) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (462925692705 : Int) * 549755813888 = (462925692705 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G032082P04AtanValue.lo = q11EdgeS004G032082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082P04.a.hi = N3.frac (231462846353) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (231462846353 : Int) * 274877906944 = (231462846353 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G032082P04AtanValue.hi = q11EdgeS004G032082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082P04_exact : edge (q11EdgeS004G032082X - pinnedEdge 4) q11EdgeS004G032082Y = q11EdgeS004G032082P04 := by
  rw [q11EdgeS004G032082P04U_exact]
  exact q11EdgeS004G032082P04AtU_exact

end Li2Lean.P0.Q11Data
end
