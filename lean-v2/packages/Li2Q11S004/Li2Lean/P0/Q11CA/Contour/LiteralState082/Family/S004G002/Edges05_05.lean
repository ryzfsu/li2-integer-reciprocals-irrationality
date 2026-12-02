/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G002.Coordinates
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
def q11EdgeS004G002082P05U : Rat := ((145839474412638928693 : Rat) / 107121074509716222500)
def q11EdgeS004G002082P05LogArgument : Rat := ((25003514980595049036517140436906738688249 : Rat) / 11474924604116174638656557479669506250000)
def q11EdgeS004G002082P05AtanArgument : Rat := ((145839474412638928693 : Rat) / 61109432035000000000)
theorem q11EdgeS004G002082P05U_exact : q11EdgeS004G002082X - pinnedEdge 5 = q11EdgeS004G002082P05U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 32 - (28 : Int) * 214242149019432445000) * (107121074509716222500 : Int) = (145839474412638928693 : Int) * 214242149019432445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G002082X - pinnedEdge 5) = N3.frac (145839474412638928693) (107121074509716222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082P05U = N3.frac (145839474412638928693) (107121074509716222500) := rfl
  have hInt9 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (145839474412638928693 : Int) * 107121074509716222500 = (145839474412638928693 : Int) * 107121074509716222500 := rfl
  have hBridge12 : (q11EdgeS004G002082X - pinnedEdge 5) = q11EdgeS004G002082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082P05LogArgument_exact : q11EdgeS004G002082P05U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082P05LogArgument := by
  have hBridge1 : q11EdgeS004G002082P05U = N3.frac (145839474412638928693) (107121074509716222500) := rfl
  have hInt2 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (145839474412638928693 : Int) * (145839474412638928693 : Int) * (11474924604116174638656557479669506250000 : Int) = (21269152296954764795292140436906738688249 : Int) * 107121074509716222500 * 107121074509716222500 := rfl
  have hBridge6 : (q11EdgeS004G002082P05U * q11EdgeS004G002082P05U) = N3.frac (21269152296954764795292140436906738688249) (11474924604116174638656557479669506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05U ^ 2) = (q11EdgeS004G002082P05U * q11EdgeS004G002082P05U) := pow_two q11EdgeS004G002082P05U
  have hBridge8 : (q11EdgeS004G002082P05U ^ 2) = N3.frac (21269152296954764795292140436906738688249) (11474924604116174638656557479669506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt10 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24443772814000000 : Int) * (24443772814000000 : Int) * (1835987936658587942185049196747121 : Int) = (597498029382445478596000000000000 : Int) * 42848429803886489 * 42848429803886489 := rfl
  have hBridge14 : (q11EdgeS004G002082Y * q11EdgeS004G002082Y) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G002082Y ^ 2) = (q11EdgeS004G002082Y * q11EdgeS004G002082Y) := pow_two q11EdgeS004G002082Y
  have hBridge16 : (q11EdgeS004G002082Y ^ 2) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := hBridge15.trans hBridge14
  have hInt17 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((21269152296954764795292140436906738688249 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 11474924604116174638656557479669506250000) * (11474924604116174638656557479669506250000 : Int) = (25003514980595049036517140436906738688249 : Int) * 11474924604116174638656557479669506250000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082P05U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (25003514980595049036517140436906738688249) (11474924604116174638656557479669506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082P05LogArgument = N3.frac (25003514980595049036517140436906738688249) (11474924604116174638656557479669506250000) := rfl
  have hInt23 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25003514980595049036517140436906738688249 : Int) * 11474924604116174638656557479669506250000 = (25003514980595049036517140436906738688249 : Int) * 11474924604116174638656557479669506250000 := rfl
  have hBridge26 : ((q11EdgeS004G002082P05U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082P05AtanArgument_exact : q11EdgeS004G002082P05U / q11EdgeS004G002082Y = q11EdgeS004G002082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G002082P05U = N3.frac (145839474412638928693) (107121074509716222500) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (145839474412638928693 : Int) * 42848429803886489 * (61109432035000000000 : Int) = (145839474412638928693 : Int) * 107121074509716222500 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082P05U / q11EdgeS004G002082Y) = N3.frac (145839474412638928693) (61109432035000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082P05AtanArgument = N3.frac (145839474412638928693) (61109432035000000000) := rfl
  have hInt10 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (145839474412638928693 : Int) * 61109432035000000000 = (145839474412638928693 : Int) * 61109432035000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082P05U / q11EdgeS004G002082Y) = q11EdgeS004G002082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082P05LogK : Int := 1
def q11EdgeS004G002082P05LogDown : Rat := ((18717208667 : Rat) / 17179869184)
def q11EdgeS004G002082P05LogUp : Rat := ((1197901354689 : Rat) / 1099511627776)
def q11EdgeS004G002082P05LogY : Rat := ((1537339483 : Rat) / 35897077851)
theorem q11EdgeS004G002082P05LogK_exact : logRed q11EdgeS004G002082P05LogArgument = q11EdgeS004G002082P05LogK := by
  have hBridge1 : q11EdgeS004G002082P05LogArgument = N3.frac (25003514980595049036517140436906738688249) (11474924604116174638656557479669506250000) := rfl
  have hInt2 : (11474924604116174638656557479669506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2885068934902407393609107479984379875751 : Int) * 25003514980595049036517140436906738688249 + (6286478283962362865134313014416937368455 : Int) * 11474924604116174638656557479669506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082P05LogArgument.num = (25003514980595049036517140436906738688249 : Int) ∧ q11EdgeS004G002082P05LogArgument.den = (11474924604116174638656557479669506250000 : Nat) := N3.canonical hInt2 (-2885068934902407393609107479984379875751) (6286478283962362865134313014416937368455) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 25003514980595049036517140436906738688249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25003514980595049036517140436906738688249 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25003514980595049036517140436906738688249 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 11474924604116174638656557479669506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (11474924604116174638656557479669506250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 11474924604116174638656557479669506250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22949849208232349277313114959339012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25003514980595049036517140436906738688249 : Int) * 1 * (22949849208232349277313114959339012500000 : Int) = (25003514980595049036517140436906738688249 : Int) * 11474924604116174638656557479669506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082P05LogArgument / pow2z (1 : Int)) = N3.frac (25003514980595049036517140436906738688249) (22949849208232349277313114959339012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (22949849208232349277313114959339012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22949849208232349277313114959339012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25003514980595049036517140436906738688249 : Int) * 3 ≤ (4 : Int) * 22949849208232349277313114959339012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16788851891144249999701038526635833935253 rfl
  have hBridge42 : (q11EdgeS004G002082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (22949849208232349277313114959339012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22949849208232349277313114959339012499999 rfl
  have hInt45 : (2 : Int) * 22949849208232349277313114959339012500000 ≤ (25003514980595049036517140436906738688249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29110846525320448554925191392042191064747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G002082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 133 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G002082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25003514980595049036517140436906738688249 : Int) - (Nat.log2 11474924604116174638656557479669506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G002082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G002082P05LogDown_exact : rdn (q11EdgeS004G002082P05LogArgument / pow2z q11EdgeS004G002082P05LogK) = q11EdgeS004G002082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P05LogArgument = N3.frac (25003514980595049036517140436906738688249) (11474924604116174638656557479669506250000) := rfl
  have hInt10 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22949849208232349277313114959339012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25003514980595049036517140436906738688249 : Int) * 1 * (22949849208232349277313114959339012500000 : Int) = (25003514980595049036517140436906738688249 : Int) * 11474924604116174638656557479669506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P05LogArgument / pow2z q11EdgeS004G002082P05LogK) = N3.frac (25003514980595049036517140436906738688249) (22949849208232349277313114959339012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (22949849208232349277313114959339012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197901354688 : Int) * 22949849208232349277313114959339012500000 ≤ (25003514980595049036517140436906738688249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8808018069343352966838970621967393204224 rfl
  have hInt18 : (25003514980595049036517140436906738688249 : Int) * 1099511627776 < ((1197901354688 : Int)+1) * 22949849208232349277313114959339012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14141831138888996310474144337371619295775 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082P05LogArgument / pow2z q11EdgeS004G002082P05LogK)) = N3.frac (1197901354688) 1099511627776 := root129_rdn_cert (1197901354688 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P05LogDown = N3.frac (18717208667) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197901354688 : Int) * 17179869184 = (18717208667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082P05LogArgument / pow2z q11EdgeS004G002082P05LogK)) = q11EdgeS004G002082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P05LogUp_exact : rup (q11EdgeS004G002082P05LogArgument / pow2z q11EdgeS004G002082P05LogK) = q11EdgeS004G002082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P05LogArgument = N3.frac (25003514980595049036517140436906738688249) (11474924604116174638656557479669506250000) := rfl
  have hInt10 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22949849208232349277313114959339012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25003514980595049036517140436906738688249 : Int) * 1 * (22949849208232349277313114959339012500000 : Int) = (25003514980595049036517140436906738688249 : Int) * 11474924604116174638656557479669506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P05LogArgument / pow2z q11EdgeS004G002082P05LogK) = N3.frac (25003514980595049036517140436906738688249) (22949849208232349277313114959339012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (22949849208232349277313114959339012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197901354689 : Int)-1) * 22949849208232349277313114959339012500000 < (25003514980595049036517140436906738688249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8808018069343352966838970621967393204223 rfl
  have hInt18 : (25003514980595049036517140436906738688249 : Int) * 1099511627776 ≤ (1197901354689 : Int) * 22949849208232349277313114959339012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14141831138888996310474144337371619295776 rfl
  have hBridge19 : (rup (q11EdgeS004G002082P05LogArgument / pow2z q11EdgeS004G002082P05LogK)) = N3.frac (1197901354689) 1099511627776 := root129_rup_cert (1197901354689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P05LogUp = N3.frac (1197901354689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197901354689 : Int) * 1099511627776 = (1197901354689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082P05LogArgument / pow2z q11EdgeS004G002082P05LogK)) = q11EdgeS004G002082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P05LogY_exact : logCoordinate q11EdgeS004G002082P05LogDown = q11EdgeS004G002082P05LogY := by
  have hBridge1 : q11EdgeS004G002082P05LogDown = N3.frac (18717208667) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((18717208667 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (1537339483 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082P05LogDown - (1 : Rat)) = N3.frac (1537339483) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((18717208667 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (35897077851 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082P05LogDown + (1 : Rat)) = N3.frac (35897077851) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1537339483 : Int) * 17179869184 * (35897077851 : Int) = (1537339483 : Int) * 17179869184 * (35897077851 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082P05LogDown - (1 : Rat)) / (q11EdgeS004G002082P05LogDown + (1 : Rat))) = N3.frac (1537339483) (35897077851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082P05LogDown = ((q11EdgeS004G002082P05LogDown - (1 : Rat)) / (q11EdgeS004G002082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082P05LogDown = N3.frac (1537339483) (35897077851) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt23 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1537339483 : Int) * 35897077851 = (1537339483 : Int) * 35897077851 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082P05LogDown = q11EdgeS004G002082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082P05LogH0 : Rat := ((456242950692063671072002731600994342214761442629023587900700868684362180755200445931068577113027556581225444 : Rat) / 455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795)
def q11EdgeS004G002082P05LogH1 : Rat := ((118078079477423647864889282632762949360973998544703706166275492412183129443297568013241 : Rat) / 353844337509483755366251253616681844463630144603890518348404016282550216354827360942795)
def q11EdgeS004G002082P05LogH2 : Rat := ((54991231549523422402916121051822558494745796502664756300704900384 : Rat) / 274595904914934274426949425786545447264742765061767460490983673795)
def q11EdgeS004G002082P05LogH3 : Rat := ((6097163391197165928456624231594736580198125 : Rat) / 42619255419923554520262787257780392756440959)
def q11EdgeS004G002082P05LogH4 : Rat := ((525773070178600700956 : Rat) / 4724867393549434186737)
def q11EdgeS004G002082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P05LogP1 : Rat := ((2363412685990707289 : Rat) / 1288600198240754778201)
def q11EdgeS004G002082P05LogP2 : Rat := ((5585719524301809573870622862477729521 : Rat) / 1660490470906112513776472230822612704796401)
def q11EdgeS004G002082P05LogP3 : Rat := ((13201360384120875562375690002754486492757105121625178569 : Rat) / 2139708349986500839690515006128925563101891675805980211618054601)
def q11EdgeS004G002082P05LogP4 : Rat := ((31200262604166433834689605764845208559776602714153924595898043699234889441 : Rat) / 2757228603970003288568191586623494891924390737173172870247304022980910776790862552801)
def q11EdgeS004G002082P05LogP5 : Rat := ((73739096444928411156780415071447506455415171697732686953048412010568633893104487777307835449 : Rat) / 3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001)
def q11EdgeS004G002082P05LogP6 : Rat := ((174275915991436071177094920755635497052076104158128782206098894102824525954829571075987856329649551941136887761 : Rat) / 4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201)
theorem q11EdgeS004G002082P05LogH6_exact : hsum (q11EdgeS004G002082P05LogY ^ 2) 6 0 = q11EdgeS004G002082P05LogH6 := by
  have hBridge1 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt2 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge6 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge8 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082P05LogH5_exact : hsum (q11EdgeS004G002082P05LogY ^ 2) 5 1 = q11EdgeS004G002082P05LogH5 := by
  have hBridge1 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt2 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge6 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge8 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2363412685990707289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1288600198240754778201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH6)) = q11EdgeS004G002082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 5 0 q11EdgeS004G002082P05LogH6 q11EdgeS004G002082P05LogH5 q11EdgeS004G002082P05LogH6_exact hBridge32
theorem q11EdgeS004G002082P05LogH4_exact : hsum (q11EdgeS004G002082P05LogY ^ 2) 4 2 = q11EdgeS004G002082P05LogH4 := by
  have hBridge1 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt2 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge6 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge8 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P05LogH4 = N3.frac (525773070178600700956) (4724867393549434186737) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14174602180648302560211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2363412685990707289 : Int) * (1 : Int) * (14174602180648302560211 : Int) = (2363412685990707289 : Int) * 1288600198240754778201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH5) = N3.frac (2363412685990707289) (14174602180648302560211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14174602180648302560211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4724867393549434186737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14174602180648302560211 + (2363412685990707289 : Int) * 9) * (4724867393549434186737 : Int) = (525773070178600700956 : Int) * 9 * 14174602180648302560211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH5)) = N3.frac (525773070178600700956) (4724867393549434186737) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4724867393549434186737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4724867393549434186737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (525773070178600700956 : Int) * 4724867393549434186737 = (525773070178600700956 : Int) * 4724867393549434186737 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH5)) = q11EdgeS004G002082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 4 1 q11EdgeS004G002082P05LogH5 q11EdgeS004G002082P05LogH4 q11EdgeS004G002082P05LogH5_exact hBridge32
theorem q11EdgeS004G002082P05LogH3_exact : hsum (q11EdgeS004G002082P05LogY ^ 2) 3 3 = q11EdgeS004G002082P05LogH3 := by
  have hBridge1 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt2 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge6 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge8 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P05LogH3 = N3.frac (6097163391197165928456624231594736580198125) (42619255419923554520262787257780392756440959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P05LogH4 = N3.frac (525773070178600700956) (4724867393549434186737) := rfl
  have hInt19 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4724867393549434186737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6088465059989079217180398179682913250920137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2363412685990707289 : Int) * (525773070178600700956 : Int) * (6088465059989079217180398179682913250920137 : Int) = (1242618744012387325175150273117618468284 : Int) * 1288600198240754778201 * 4724867393549434186737 := rfl
  have hBridge23 : ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH4) = N3.frac (1242618744012387325175150273117618468284) (6088465059989079217180398179682913250920137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6088465059989079217180398179682913250920137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42619255419923554520262787257780392756440959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6088465059989079217180398179682913250920137 + (1242618744012387325175150273117618468284 : Int) * 7) * (42619255419923554520262787257780392756440959 : Int) = (6097163391197165928456624231594736580198125 : Int) * 7 * 6088465059989079217180398179682913250920137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH4)) = N3.frac (6097163391197165928456624231594736580198125) (42619255419923554520262787257780392756440959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42619255419923554520262787257780392756440959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42619255419923554520262787257780392756440959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6097163391197165928456624231594736580198125 : Int) * 42619255419923554520262787257780392756440959 = (6097163391197165928456624231594736580198125 : Int) * 42619255419923554520262787257780392756440959 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH4)) = q11EdgeS004G002082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 3 2 q11EdgeS004G002082P05LogH4 q11EdgeS004G002082P05LogH3 q11EdgeS004G002082P05LogH4_exact hBridge32
theorem q11EdgeS004G002082P05LogH2_exact : hsum (q11EdgeS004G002082P05LogY ^ 2) 2 4 = q11EdgeS004G002082P05LogH2 := by
  have hBridge1 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt2 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge6 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge8 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P05LogH2 = N3.frac (54991231549523422402916121051822558494745796502664756300704900384) (274595904914934274426949425786545447264742765061767460490983673795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P05LogH3 = N3.frac (6097163391197165928456624231594736580198125) (42619255419923554520262787257780392756440959) := rfl
  have hInt19 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42619255419923554520262787257780392756440959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54919180982986854885389885157309089452948553012353492098196734759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2363412685990707289 : Int) * (6097163391197165928456624231594736580198125 : Int) * (54919180982986854885389885157309089452948553012353492098196734759 : Int) = (14410113307313503505247178902693808359448698062252840501633125 : Int) * 1288600198240754778201 * 42619255419923554520262787257780392756440959 := rfl
  have hBridge23 : ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH3) = N3.frac (14410113307313503505247178902693808359448698062252840501633125) (54919180982986854885389885157309089452948553012353492098196734759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54919180982986854885389885157309089452948553012353492098196734759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274595904914934274426949425786545447264742765061767460490983673795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54919180982986854885389885157309089452948553012353492098196734759 + (14410113307313503505247178902693808359448698062252840501633125 : Int) * 5) * (274595904914934274426949425786545447264742765061767460490983673795 : Int) = (54991231549523422402916121051822558494745796502664756300704900384 : Int) * 5 * 54919180982986854885389885157309089452948553012353492098196734759 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH3)) = N3.frac (54991231549523422402916121051822558494745796502664756300704900384) (274595904914934274426949425786545447264742765061767460490983673795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (274595904914934274426949425786545447264742765061767460490983673795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274595904914934274426949425786545447264742765061767460490983673795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54991231549523422402916121051822558494745796502664756300704900384 : Int) * 274595904914934274426949425786545447264742765061767460490983673795 = (54991231549523422402916121051822558494745796502664756300704900384 : Int) * 274595904914934274426949425786545447264742765061767460490983673795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH3)) = q11EdgeS004G002082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 2 3 q11EdgeS004G002082P05LogH3 q11EdgeS004G002082P05LogH2 q11EdgeS004G002082P05LogH3_exact hBridge32
theorem q11EdgeS004G002082P05LogH1_exact : hsum (q11EdgeS004G002082P05LogY ^ 2) 1 5 = q11EdgeS004G002082P05LogH1 := by
  have hBridge1 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt2 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge6 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge8 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P05LogH1 = N3.frac (118078079477423647864889282632762949360973998544703706166275492412183129443297568013241) (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P05LogH2 = N3.frac (54991231549523422402916121051822558494745796502664756300704900384) (274595904914934274426949425786545447264742765061767460490983673795) := rfl
  have hInt19 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (274595904914934274426949425786545447264742765061767460490983673795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2363412685990707289 : Int) * (54991231549523422402916121051822558494745796502664756300704900384 : Int) * (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 : Int) = (129966974262396076138864760535667873097283676740200050140820317999723991688447698976 : Int) * 1288600198240754778201 * 274595904914934274426949425786545447264742765061767460490983673795 := rfl
  have hBridge23 : ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH2) = N3.frac (129966974262396076138864760535667873097283676740200050140820317999723991688447698976) (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 + (129966974262396076138864760535667873097283676740200050140820317999723991688447698976 : Int) * 3) * (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 : Int) = (118078079477423647864889282632762949360973998544703706166275492412183129443297568013241 : Int) * 3 * 353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH2)) = N3.frac (118078079477423647864889282632762949360973998544703706166275492412183129443297568013241) (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118078079477423647864889282632762949360973998544703706166275492412183129443297568013241 : Int) * 353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 = (118078079477423647864889282632762949360973998544703706166275492412183129443297568013241 : Int) * 353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH2)) = q11EdgeS004G002082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 1 4 q11EdgeS004G002082P05LogH2 q11EdgeS004G002082P05LogH1 q11EdgeS004G002082P05LogH2_exact hBridge32
theorem q11EdgeS004G002082P05LogH0_exact : hsum (q11EdgeS004G002082P05LogY ^ 2) 0 6 = q11EdgeS004G002082P05LogH0 := by
  have hBridge1 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt2 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge6 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge8 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P05LogH0 = N3.frac (456242950692063671072002731600994342214761442629023587900700868684362180755200445931068577113027556581225444) (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P05LogH1 = N3.frac (118078079477423647864889282632762949360973998544703706166275492412183129443297568013241) (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795) := rfl
  have hInt19 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2363412685990707289 : Int) * (118078079477423647864889282632762949360973998544703706166275492412183129443297568013241 : Int) * (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 : Int) = (279067230974362034492257415575537250599997956256779111217601572015818232984100479214449440188776107213649 : Int) * 1288600198240754778201 * 353844337509483755366251253616681844463630144603890518348404016282550216354827360942795 := rfl
  have hBridge23 : ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH1) = N3.frac (279067230974362034492257415575537250599997956256779111217601572015818232984100479214449440188776107213649) (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 + (279067230974362034492257415575537250599997956256779111217601572015818232984100479214449440188776107213649 : Int) * 1) * (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 : Int) = (456242950692063671072002731600994342214761442629023587900700868684362180755200445931068577113027556581225444 : Int) * 1 * 455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH1)) = N3.frac (456242950692063671072002731600994342214761442629023587900700868684362180755200445931068577113027556581225444) (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (456242950692063671072002731600994342214761442629023587900700868684362180755200445931068577113027556581225444 : Int) * 455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 = (456242950692063671072002731600994342214761442629023587900700868684362180755200445931068577113027556581225444 : Int) * 455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P05LogY ^ 2) * q11EdgeS004G002082P05LogH1)) = q11EdgeS004G002082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 0 5 q11EdgeS004G002082P05LogH1 q11EdgeS004G002082P05LogH0 q11EdgeS004G002082P05LogH1_exact hBridge32
theorem q11EdgeS004G002082P05LogP0_exact : (q11EdgeS004G002082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P05LogP0 := by
  have hBridge1 : q11EdgeS004G002082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082P05LogP1_exact : (q11EdgeS004G002082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P05LogP1 := by
  have hBridge1 : q11EdgeS004G002082P05LogP1 = N3.frac (2363412685990707289) (1288600198240754778201) := rfl
  have hBridge2 : q11EdgeS004G002082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt4 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge8 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge10 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2363412685990707289 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 1 * 1288600198240754778201 := rfl
  have hBridge15 : (q11EdgeS004G002082P05LogP0 * (q11EdgeS004G002082P05LogY ^ 2)) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2363412685990707289 : Int) * 1288600198240754778201 = (2363412685990707289 : Int) * 1288600198240754778201 := rfl
  have hBridge19 : (q11EdgeS004G002082P05LogP0 * (q11EdgeS004G002082P05LogY ^ 2)) = q11EdgeS004G002082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 0 q11EdgeS004G002082P05LogP0 q11EdgeS004G002082P05LogP1 q11EdgeS004G002082P05LogP0_exact hBridge19
theorem q11EdgeS004G002082P05LogP2_exact : (q11EdgeS004G002082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P05LogP2 := by
  have hBridge1 : q11EdgeS004G002082P05LogP2 = N3.frac (5585719524301809573870622862477729521) (1660490470906112513776472230822612704796401) := rfl
  have hBridge2 : q11EdgeS004G002082P05LogP1 = N3.frac (2363412685990707289) (1288600198240754778201) := rfl
  have hBridge3 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt4 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge8 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge10 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge9.trans hBridge8
  have hInt11 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1660490470906112513776472230822612704796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2363412685990707289 : Int) * (2363412685990707289 : Int) * (1660490470906112513776472230822612704796401 : Int) = (5585719524301809573870622862477729521 : Int) * 1288600198240754778201 * 1288600198240754778201 := rfl
  have hBridge15 : (q11EdgeS004G002082P05LogP1 * (q11EdgeS004G002082P05LogY ^ 2)) = N3.frac (5585719524301809573870622862477729521) (1660490470906112513776472230822612704796401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1660490470906112513776472230822612704796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1660490470906112513776472230822612704796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5585719524301809573870622862477729521 : Int) * 1660490470906112513776472230822612704796401 = (5585719524301809573870622862477729521 : Int) * 1660490470906112513776472230822612704796401 := rfl
  have hBridge19 : (q11EdgeS004G002082P05LogP1 * (q11EdgeS004G002082P05LogY ^ 2)) = q11EdgeS004G002082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 1 q11EdgeS004G002082P05LogP1 q11EdgeS004G002082P05LogP2 q11EdgeS004G002082P05LogP1_exact hBridge19
theorem q11EdgeS004G002082P05LogP3_exact : (q11EdgeS004G002082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P05LogP3 := by
  have hBridge1 : q11EdgeS004G002082P05LogP3 = N3.frac (13201360384120875562375690002754486492757105121625178569) (2139708349986500839690515006128925563101891675805980211618054601) := rfl
  have hBridge2 : q11EdgeS004G002082P05LogP2 = N3.frac (5585719524301809573870622862477729521) (1660490470906112513776472230822612704796401) := rfl
  have hBridge3 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt4 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge8 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge10 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge9.trans hBridge8
  have hInt11 : (1660490470906112513776472230822612704796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2139708349986500839690515006128925563101891675805980211618054601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5585719524301809573870622862477729521 : Int) * (2363412685990707289 : Int) * (2139708349986500839690515006128925563101891675805980211618054601 : Int) = (13201360384120875562375690002754486492757105121625178569 : Int) * 1660490470906112513776472230822612704796401 * 1288600198240754778201 := rfl
  have hBridge15 : (q11EdgeS004G002082P05LogP2 * (q11EdgeS004G002082P05LogY ^ 2)) = N3.frac (13201360384120875562375690002754486492757105121625178569) (2139708349986500839690515006128925563101891675805980211618054601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2139708349986500839690515006128925563101891675805980211618054601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2139708349986500839690515006128925563101891675805980211618054601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13201360384120875562375690002754486492757105121625178569 : Int) * 2139708349986500839690515006128925563101891675805980211618054601 = (13201360384120875562375690002754486492757105121625178569 : Int) * 2139708349986500839690515006128925563101891675805980211618054601 := rfl
  have hBridge19 : (q11EdgeS004G002082P05LogP2 * (q11EdgeS004G002082P05LogY ^ 2)) = q11EdgeS004G002082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 2 q11EdgeS004G002082P05LogP2 q11EdgeS004G002082P05LogP3 q11EdgeS004G002082P05LogP2_exact hBridge19
theorem q11EdgeS004G002082P05LogP4_exact : (q11EdgeS004G002082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P05LogP4 := by
  have hBridge1 : q11EdgeS004G002082P05LogP4 = N3.frac (31200262604166433834689605764845208559776602714153924595898043699234889441) (2757228603970003288568191586623494891924390737173172870247304022980910776790862552801) := rfl
  have hBridge2 : q11EdgeS004G002082P05LogP3 = N3.frac (13201360384120875562375690002754486492757105121625178569) (2139708349986500839690515006128925563101891675805980211618054601) := rfl
  have hBridge3 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt4 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge8 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge10 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge9.trans hBridge8
  have hInt11 : (2139708349986500839690515006128925563101891675805980211618054601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2757228603970003288568191586623494891924390737173172870247304022980910776790862552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13201360384120875562375690002754486492757105121625178569 : Int) * (2363412685990707289 : Int) * (2757228603970003288568191586623494891924390737173172870247304022980910776790862552801 : Int) = (31200262604166433834689605764845208559776602714153924595898043699234889441 : Int) * 2139708349986500839690515006128925563101891675805980211618054601 * 1288600198240754778201 := rfl
  have hBridge15 : (q11EdgeS004G002082P05LogP3 * (q11EdgeS004G002082P05LogY ^ 2)) = N3.frac (31200262604166433834689605764845208559776602714153924595898043699234889441) (2757228603970003288568191586623494891924390737173172870247304022980910776790862552801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2757228603970003288568191586623494891924390737173172870247304022980910776790862552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2757228603970003288568191586623494891924390737173172870247304022980910776790862552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31200262604166433834689605764845208559776602714153924595898043699234889441 : Int) * 2757228603970003288568191586623494891924390737173172870247304022980910776790862552801 = (31200262604166433834689605764845208559776602714153924595898043699234889441 : Int) * 2757228603970003288568191586623494891924390737173172870247304022980910776790862552801 := rfl
  have hBridge19 : (q11EdgeS004G002082P05LogP3 * (q11EdgeS004G002082P05LogY ^ 2)) = q11EdgeS004G002082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 3 q11EdgeS004G002082P05LogP3 q11EdgeS004G002082P05LogP4 q11EdgeS004G002082P05LogP3_exact hBridge19
theorem q11EdgeS004G002082P05LogP5_exact : (q11EdgeS004G002082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P05LogP5 := by
  have hBridge1 : q11EdgeS004G002082P05LogP5 = N3.frac (73739096444928411156780415071447506455415171697732686953048412010568633893104487777307835449) (3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001) := rfl
  have hBridge2 : q11EdgeS004G002082P05LogP4 = N3.frac (31200262604166433834689605764845208559776602714153924595898043699234889441) (2757228603970003288568191586623494891924390737173172870247304022980910776790862552801) := rfl
  have hBridge3 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt4 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge8 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge10 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge9.trans hBridge8
  have hInt11 : (2757228603970003288568191586623494891924390737173172870247304022980910776790862552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31200262604166433834689605764845208559776602714153924595898043699234889441 : Int) * (2363412685990707289 : Int) * (3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001 : Int) = (73739096444928411156780415071447506455415171697732686953048412010568633893104487777307835449 : Int) * 2757228603970003288568191586623494891924390737173172870247304022980910776790862552801 * 1288600198240754778201 := rfl
  have hBridge15 : (q11EdgeS004G002082P05LogP4 * (q11EdgeS004G002082P05LogY ^ 2)) = N3.frac (73739096444928411156780415071447506455415171697732686953048412010568633893104487777307835449) (3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73739096444928411156780415071447506455415171697732686953048412010568633893104487777307835449 : Int) * 3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001 = (73739096444928411156780415071447506455415171697732686953048412010568633893104487777307835449 : Int) * 3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001 := rfl
  have hBridge19 : (q11EdgeS004G002082P05LogP4 * (q11EdgeS004G002082P05LogY ^ 2)) = q11EdgeS004G002082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 4 q11EdgeS004G002082P05LogP4 q11EdgeS004G002082P05LogP5 q11EdgeS004G002082P05LogP4_exact hBridge19
theorem q11EdgeS004G002082P05LogP6_exact : (q11EdgeS004G002082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P05LogP6 := by
  have hBridge1 : q11EdgeS004G002082P05LogP6 = N3.frac (174275915991436071177094920755635497052076104158128782206098894102824525954829571075987856329649551941136887761) (4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201) := rfl
  have hBridge2 : q11EdgeS004G002082P05LogP5 = N3.frac (73739096444928411156780415071447506455415171697732686953048412010568633893104487777307835449) (3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001) := rfl
  have hBridge3 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hInt4 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge8 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge10 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge9.trans hBridge8
  have hInt11 : (3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73739096444928411156780415071447506455415171697732686953048412010568633893104487777307835449 : Int) * (2363412685990707289 : Int) * (4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201 : Int) = (174275915991436071177094920755635497052076104158128782206098894102824525954829571075987856329649551941136887761 : Int) * 3552965325670825784707873824821445233486972296151429678879090393083218409264023471053408787061081406291001 * 1288600198240754778201 := rfl
  have hBridge15 : (q11EdgeS004G002082P05LogP5 * (q11EdgeS004G002082P05LogY ^ 2)) = N3.frac (174275915991436071177094920755635497052076104158128782206098894102824525954829571075987856329649551941136887761) (4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174275915991436071177094920755635497052076104158128782206098894102824525954829571075987856329649551941136887761 : Int) * 4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201 = (174275915991436071177094920755635497052076104158128782206098894102824525954829571075987856329649551941136887761 : Int) * 4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201 := rfl
  have hBridge19 : (q11EdgeS004G002082P05LogP5 * (q11EdgeS004G002082P05LogY ^ 2)) = q11EdgeS004G002082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05LogY ^ 2) 5 q11EdgeS004G002082P05LogP5 q11EdgeS004G002082P05LogP6 q11EdgeS004G002082P05LogP5_exact hBridge19
def q11EdgeS004G002082P05LogPositive : QI := ⟨((53522317613 : Rat) / 68719476736), ((428178540905 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082P05LogPositive_exact : logPos q11EdgeS004G002082P05LogArgument q11EdgeS004G002082P05LogK = q11EdgeS004G002082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082P05LogArgument q11EdgeS004G002082P05LogK q11EdgeS004G002082P05LogDown q11EdgeS004G002082P05LogUp q11EdgeS004G002082P05LogY q11EdgeS004G002082P05LogH0 q11EdgeS004G002082P05LogP6 q11EdgeS004G002082P05LogPositive
    q11EdgeS004G002082P05LogDown_exact q11EdgeS004G002082P05LogUp_exact q11EdgeS004G002082P05LogY_exact q11EdgeS004G002082P05LogH0_exact q11EdgeS004G002082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P05LogDown = N3.frac (18717208667) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G002082P05LogUp = N3.frac (1197901354689) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082P05LogY = N3.frac (1537339483) (35897077851) := rfl
  have hBridge7 : q11EdgeS004G002082P05LogH0 = N3.frac (456242950692063671072002731600994342214761442629023587900700868684362180755200445931068577113027556581225444) (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795) := rfl
  have hBridge8 : q11EdgeS004G002082P05LogP6 = N3.frac (174275915991436071177094920755635497052076104158128782206098894102824525954829571075987856329649551941136887761) (4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (18717208667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18717208666 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (35897077851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35897077850 rfl
  have hInt15 : (0 : Int) * 35897077851 ≤ (1537339483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1537339483 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G002082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1537339483 : Int) * (456242950692063671072002731600994342214761442629023587900700868684362180755200445931068577113027556581225444 : Int) * (16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545 : Int) = (701400301939331656288914735174060404346366431179637283418068528800868245146952403109038419976487416399334371585405452 : Int) * 35897077851 * 455963883461089309037510474185418804964161444672766808789483267112346362522216345451854127672838780474011795 := rfl
  have hBridge21 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogH0) = N3.frac (701400301939331656288914735174060404346366431179637283418068528800868245146952403109038419976487416399334371585405452) (16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (701400301939331656288914735174060404346366431179637283418068528800868245146952403109038419976487416399334371585405452 : Int) * (16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545 : Int) = (1402800603878663312577829470348120808692732862359274566836137057601736490293904806218076839952974832798668743170810904 : Int) * 1 * 16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogH0)) = N3.frac (1402800603878663312577829470348120808692732862359274566836137057601736490293904806218076839952974832798668743170810904) (16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (164349451819568914112109590028710789719357046003109025428395974209804160582512851558719792759942904591911417993327621798847260594521567051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1537339483 : Int) * (174275915991436071177094920755635497052076104158128782206098894102824525954829571075987856329649551941136887761 : Int) * (164349451819568914112109590028710789719357046003109025428395974209804160582512851558719792759942904591911417993327621798847260594521567051 : Int) = (267921246589625762090946306916394644374486702043111852284143673306908005571117774151070924764101719752369029462724767563 : Int) * 35897077851 * 4578351823001953967935794976157787582790649306857671595169641436834517134538245831733669846004170914594577426828993111817269201 := rfl
  have hBridge31 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) = N3.frac (267921246589625762090946306916394644374486702043111852284143673306908005571117774151070924764101719752369029462724767563) (164349451819568914112109590028710789719357046003109025428395974209804160582512851558719792759942904591911417993327621798847260594521567051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (35897077851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1537339483 : Int) * (1537339483 : Int) * (1288600198240754778201 : Int) = (2363412685990707289 : Int) * 35897077851 * 35897077851 := rfl
  have hBridge36 : (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) = N3.frac (2363412685990707289) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G002082P05LogY ^ 2) = (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogY) := pow_two q11EdgeS004G002082P05LogY
  have hBridge38 : (q11EdgeS004G002082P05LogY ^ 2) = N3.frac (2363412685990707289) (1288600198240754778201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1288600198240754778201 - (2363412685990707289 : Int) * 1) * (1288600198240754778201 : Int) = (1286236785554764070912 : Int) * 1 * 1288600198240754778201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2)) = N3.frac (1286236785554764070912) (1288600198240754778201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (164349451819568914112109590028710789719357046003109025428395974209804160582512851558719792759942904591911417993327621798847260594521567051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1288600198240754778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (164048019629898075288648387992567175036095344383562392494111375462183968253766356147266582530493337902566893843350650293549540837123162112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1286236785554764070912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (267921246589625762090946306916394644374486702043111852284143673306908005571117774151070924764101719752369029462724767563 : Int) * 1288600198240754778201 * (164048019629898075288648387992567175036095344383562392494111375462183968253766356147266582530493337902566893843350650293549540837123162112 : Int) = (267921246589625762090946306916394644374486702043111852284143673306908005571117774151070924764101719752369029462724767563 : Int) * 164349451819568914112109590028710789719357046003109025428395974209804160582512851558719792759942904591911417993327621798847260594521567051 * (1286236785554764070912 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) / ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2))) = N3.frac (267921246589625762090946306916394644374486702043111852284143673306908005571117774151070924764101719752369029462724767563) (164048019629898075288648387992567175036095344383562392494111375462183968253766356147266582530493337902566893843350650293549540837123162112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (164048019629898075288648387992567175036095344383562392494111375462183968253766356147266582530493337902566893843350650293549540837123162112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (82024009814949037644324193996283587518047672191781196247055687731091984126883178073633291265246668951283446921675325146774770418561581056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (267921246589625762090946306916394644374486702043111852284143673306908005571117774151070924764101719752369029462724767563 : Int) * (82024009814949037644324193996283587518047672191781196247055687731091984126883178073633291265246668951283446921675325146774770418561581056 : Int) = (267921246589625762090946306916394644374486702043111852284143673306908005571117774151070924764101719752369029462724767563 : Int) * 1 * 164048019629898075288648387992567175036095344383562392494111375462183968253766356147266582530493337902566893843350650293549540837123162112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) / ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2)))) = N3.frac (267921246589625762090946306916394644374486702043111852284143673306908005571117774151070924764101719752369029462724767563) (82024009814949037644324193996283587518047672191781196247055687731091984126883178073633291265246668951283446921675325146774770418561581056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G002082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G002082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G002082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G002082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1197901354689 : Int) * 17179869184 - (18717208667 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge70 : (q11EdgeS004G002082P05LogUp - q11EdgeS004G002082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197901354688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18717208667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 17179869184 * (1197901354688 : Int) = (1 : Int) * 1099511627776 * (18717208667 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G002082P05LogUp - q11EdgeS004G002082P05LogDown) / q11EdgeS004G002082P05LogDown) = N3.frac (1) (1197901354688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (82024009814949037644324193996283587518047672191781196247055687731091984126883178073633291265246668951283446921675325146774770418561581056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1402800603878663312577829470348120808692732862359274566836137057601736490293904806218076839952974832798668743170810904 : Int) * 82024009814949037644324193996283587518047672191781196247055687731091984126883178073633291265246668951283446921675325146774770418561581056 - (267921246589625762090946306916394644374486702043111852284143673306908005571117774151070924764101719752369029462724767563 : Int) * 16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545) * (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 : Int) = (2706500609260760601279965017596360919343355432264660226001420536711204134305190667843017308832981999888907827896967694927193600963762724917 : Int) * 16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545 * 82024009814949037644324193996283587518047672191781196247055687731091984126883178073633291265246668951283446921675325146774770418561581056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) / ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2))))) = N3.frac (2706500609260760601279965017596360919343355432264660226001420536711204134305190667843017308832981999888907827896967694927193600963762724917) (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G002082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2706500609260760601279965017596360919343355432264660226001420536711204134305190667843017308832981999888907827896967694927193600963762724917 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560) * (3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000 : Int) = (2345615806457542918737194455871400963364686982826227202000738726685113947667464271677422146935532435581220287169134396875653101147803551272229547121162277 : Int) * 31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) / ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2))))) + ((q11EdgeS004G002082P05LogK : Rat) * L2.lo)) = N3.frac (2345615806457542918737194455871400963364686982826227202000738726685113947667464271677422146935532435581220287169134396875653101147803551272229547121162277) (3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (82024009814949037644324193996283587518047672191781196247055687731091984126883178073633291265246668951283446921675325146774770418561581056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1402800603878663312577829470348120808692732862359274566836137057601736490293904806218076839952974832798668743170810904 : Int) * 82024009814949037644324193996283587518047672191781196247055687731091984126883178073633291265246668951283446921675325146774770418561581056 + (267921246589625762090946306916394644374486702043111852284143673306908005571117774151070924764101719752369029462724767563 : Int) * 16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545) * (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 : Int) = (2706500609260760807579324891608197729372011757888536394356181109907330393095819114162181598593668096213519896255291904251346287261833748427 : Int) * 16367771021847014255783311371061904650837888644350939354684911909593725338736668869749917393367587160847500087407252545 * 82024009814949037644324193996283587518047672191781196247055687731091984126883178073633291265246668951283446921675325146774770418561581056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) / ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2))))) = N3.frac (2706500609260760807579324891608197729372011757888536394356181109907330393095819114162181598593668096213519896255291904251346287261833748427) (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197901354688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2706500609260760807579324891608197729372011757888536394356181109907330393095819114162181598593668096213519896255291904251346287261833748427 : Int) * 1197901354688 + (1 : Int) * 31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560) * (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 : Int) = (2706500609287122948047043427012135892322497683363593530878122507285549533484448848778436791625502038302225654066142968445885521429579161547 : Int) * 31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 * 1197901354688 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) / ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2))))) + ((q11EdgeS004G002082P05LogUp - q11EdgeS004G002082P05LogDown) / q11EdgeS004G002082P05LogDown)) = N3.frac (2706500609287122948047043427012135892322497683363593530878122507285549533484448848778436791625502038302225654066142968445885521429579161547) (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G002082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2706500609287122948047043427012135892322497683363593530878122507285549533484448848778436791625502038302225654066142968445885521429579161547 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560) * (3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000 : Int) = (2345615806460057028043401888922942325409231876642936957523576396474254759562298277101148218930444589013271625680248063511637144987321281681041906607851483 : Int) * 31579243778755379493064814688569181194448353793835760555116439776470413888850023558348817137119967546244127064845000181508286611146208706560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) / ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2))))) + ((q11EdgeS004G002082P05LogUp - q11EdgeS004G002082P05LogDown) / q11EdgeS004G002082P05LogDown)) + ((q11EdgeS004G002082P05LogK : Rat) * L2.hi)) = N3.frac (2345615806460057028043401888922942325409231876642936957523576396474254759562298277101148218930444589013271625680248063511637144987321281681041906607851483) (3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (856357081808 : Int) * 3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000 ≤ (2345615806457542918737194455871400963364686982826227202000738726685113947667464271677422146935532435581220287169134396875653101147803551272229547121162277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2664180875146958674485768584070710854253158864677965013006217003389548288399281972924693931017340392901411776433009157218204201338137059912429881316605952 rfl
  have hInt114 : (2345615806457542918737194455871400963364686982826227202000738726685113947667464271677422146935532435581220287169134396875653101147803551272229547121162277 : Int) * 1099511627776 < ((856357081808 : Int)+1) * 3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347450497186127290963070097013843931899523801512731756242405869580118563488423215669057703305776629254743529891472824203103039257318940087570118683394047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) / ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2))))) + ((q11EdgeS004G002082P05LogK : Rat) * L2.lo))) = N3.frac (856357081808) 1099511627776 := root129_rdn_cert (856357081808 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((856357081810 : Int)-1) * 3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000 < (2345615806460057028043401888922942325409231876642936957523576396474254759562298277101148218930444589013271625680248063511637144987321281681041906607851483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2416841918488797444647715790375855689620096881941520496226586905383041665270642814587371706894455587899440339599165273347981637349092374069354575385591807 rfl
  have hInt118 : (2345615806460057028043401888922942325409231876642936957523576396474254759562298277101148218930444589013271625680248063511637144987321281681041906607851483 : Int) * 1099511627776 ≤ (856357081810 : Int) * 3011631372333085965448838681084554786152682666190696769248622872969666851887705188593751634323117022156155306324481981421307240595456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594789453844288520801122890708699096532585784249176273022035967586625186617062374006379927428661434256714966725316708073325603246363625930645424614408192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) / ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2))))) + ((q11EdgeS004G002082P05LogUp - q11EdgeS004G002082P05LogDown) / q11EdgeS004G002082P05LogDown)) + ((q11EdgeS004G002082P05LogK : Rat) * L2.hi))) = N3.frac (856357081810) 1099511627776 := root129_rup_cert (856357081810 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G002082P05LogPositive.lo = N3.frac (53522317613) (68719476736) := rfl
  have hBridge121 : q11EdgeS004G002082P05LogPositive.hi = N3.frac (428178540905) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (856357081808 : Int) * 68719476736 = (53522317613 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) / ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2))))) + ((q11EdgeS004G002082P05LogK : Rat) * L2.lo))) = q11EdgeS004G002082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (856357081810 : Int) * 549755813888 = (428178540905 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P05LogY * q11EdgeS004G002082P05LogP6) / ((1 : Rat) - (q11EdgeS004G002082P05LogY ^ 2))))) + ((q11EdgeS004G002082P05LogUp - q11EdgeS004G002082P05LogDown) / q11EdgeS004G002082P05LogDown)) + ((q11EdgeS004G002082P05LogK : Rat) * L2.hi))) = q11EdgeS004G002082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G002082P05LogValue : QI := ⟨((53522317613 : Rat) / 68719476736), ((428178540905 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082P05LogValue_exact : logI q11EdgeS004G002082P05LogArgument = q11EdgeS004G002082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082P05LogArgument q11EdgeS004G002082P05LogK q11EdgeS004G002082P05LogPositive q11EdgeS004G002082P05LogValue q11EdgeS004G002082P05LogK_exact q11EdgeS004G002082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P05LogArgument = N3.frac (25003514980595049036517140436906738688249) (11474924604116174638656557479669506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11474924604116174638656557479669506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11474924604116174638656557479669506249999 rfl
  have hInt7 : (0 : Int) * 11474924604116174638656557479669506250000 < (25003514980595049036517140436906738688249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003514980595049036517140436906738688248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P05LogPositive.lo = N3.frac (53522317613) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G002082P05LogPositive.hi = N3.frac (428178540905) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G002082P05LogValue.lo = N3.frac (53522317613) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G002082P05LogValue.hi = N3.frac (428178540905) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (53522317613 : Int) * 68719476736 = (53522317613 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G002082P05LogPositive.lo = q11EdgeS004G002082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (428178540905 : Int) * 549755813888 = (428178540905 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G002082P05LogPositive.hi = q11EdgeS004G002082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082P05AtanMagnitude : Rat := ((145839474412638928693 : Rat) / 61109432035000000000)
def q11EdgeS004G002082P05AtanReduced : Rat := ((61109432035000000000 : Rat) / 145839474412638928693)
def q11EdgeS004G002082P05AtanRatio : Rat := ((-23620610342638928693 : Rat) / 352788380860277857386)
def q11EdgeS004G002082P05AtanDown : Rat := ((-73616754791 : Rat) / 1099511627776)
def q11EdgeS004G002082P05AtanUp : Rat := ((-36808377395 : Rat) / 549755813888)
def q11EdgeS004G002082P05AtanIndex : Nat := 2
theorem q11EdgeS004G002082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082P05AtanArgument = q11EdgeS004G002082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082P05AtanArgument = N3.frac (145839474412638928693) (61109432035000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61109432035000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61109432034999999999 rfl
  have hInt5 : (0 : Int) * 61109432035000000000 ≤ (145839474412638928693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145839474412638928693 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082P05AtanMagnitude = N3.frac (145839474412638928693) (61109432035000000000) := rfl
  have hInt8 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (145839474412638928693 : Int) * 61109432035000000000 = (145839474412638928693 : Int) * 61109432035000000000 := rfl
  have hBridge11 : q11EdgeS004G002082P05AtanArgument = q11EdgeS004G002082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082P05AtanMagnitude = q11EdgeS004G002082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G002082P05AtanMagnitude = N3.frac (145839474412638928693) (61109432035000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61109432035000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61109432034999999999 rfl
  have hInt5 : (1 : Int) * 61109432035000000000 < (145839474412638928693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84730042377638928692 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (145839474412638928693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (145839474412638928693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 61109432035000000000 * (145839474412638928693 : Int) = (61109432035000000000 : Int) * 1 * (145839474412638928693 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082P05AtanMagnitude) = N3.frac (61109432035000000000) (145839474412638928693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082P05AtanReduced = N3.frac (61109432035000000000) (145839474412638928693) := rfl
  have hInt14 : (145839474412638928693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (145839474412638928693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (61109432035000000000 : Int) * 145839474412638928693 = (61109432035000000000 : Int) * 145839474412638928693 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082P05AtanMagnitude) = q11EdgeS004G002082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082P05AtanIndex_exact : atIdx q11EdgeS004G002082P05AtanReduced = q11EdgeS004G002082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G002082P05AtanReduced = N3.frac (61109432035000000000) (145839474412638928693) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (145839474412638928693 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145839474412638928692 rfl
  have hInt12 : (1 : Int) * 145839474412638928693 ≤ (61109432035000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343035981867361071307 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (145839474412638928693 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145839474412638928692 rfl
  have hInt24 : (3 : Int) * 145839474412638928693 ≤ (61109432035000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51357033042083213921 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (145839474412638928693 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145839474412638928692 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (61109432035000000000 : Int) * 8 < (5 : Int) * 145839474412638928693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240321915783194643464 rfl
  have hBridge37 : q11EdgeS004G002082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G002082P05AtanIndex]
theorem q11EdgeS004G002082P05AtanRatio_exact : (q11EdgeS004G002082P05AtanReduced - (q11EdgeS004G002082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082P05AtanReduced * ((q11EdgeS004G002082P05AtanIndex : Rat) / 4)) = q11EdgeS004G002082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G002082P05AtanReduced = N3.frac (61109432035000000000) (145839474412638928693) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G002082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G002082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G002082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (145839474412638928693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291678948825277857386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((61109432035000000000 : Int) * 2 - (1 : Int) * 145839474412638928693) * (291678948825277857386 : Int) = (-23620610342638928693 : Int) * 145839474412638928693 * 2 := rfl
  have hBridge16 : (q11EdgeS004G002082P05AtanReduced - ((q11EdgeS004G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-23620610342638928693) (291678948825277857386) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (145839474412638928693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145839474412638928693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61109432035000000000 : Int) * (1 : Int) * (145839474412638928693 : Int) = (30554716017500000000 : Int) * 145839474412638928693 * 2 := rfl
  have hBridge22 : (q11EdgeS004G002082P05AtanReduced * ((q11EdgeS004G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (30554716017500000000) (145839474412638928693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (145839474412638928693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145839474412638928693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 145839474412638928693 + (30554716017500000000 : Int) * 1) * (145839474412638928693 : Int) = (176394190430138928693 : Int) * 1 * 145839474412638928693 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082P05AtanReduced * ((q11EdgeS004G002082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (176394190430138928693) (145839474412638928693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (291678948825277857386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (145839474412638928693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352788380860277857386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176394190430138928693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-23620610342638928693 : Int) * 145839474412638928693 * (352788380860277857386 : Int) = (-23620610342638928693 : Int) * 291678948825277857386 * (176394190430138928693 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P05AtanReduced - ((q11EdgeS004G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P05AtanReduced * ((q11EdgeS004G002082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-23620610342638928693) (352788380860277857386) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082P05AtanRatio = N3.frac (-23620610342638928693) (352788380860277857386) := rfl
  have hInt35 : (352788380860277857386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (352788380860277857386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-23620610342638928693 : Int) * 352788380860277857386 = (-23620610342638928693 : Int) * 352788380860277857386 := rfl
  have hBridge38 : ((q11EdgeS004G002082P05AtanReduced - ((q11EdgeS004G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P05AtanReduced * ((q11EdgeS004G002082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082P05AtanDown_exact : rdn q11EdgeS004G002082P05AtanRatio = q11EdgeS004G002082P05AtanDown := by
  have hBridge1 : q11EdgeS004G002082P05AtanRatio = N3.frac (-23620610342638928693) (352788380860277857386) := rfl
  have hInt2 : 0 < (352788380860277857386 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-73616754791 : Int) * 352788380860277857386 ≤ (-23620610342638928693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7443072646808059558 rfl
  have hInt4 : (-23620610342638928693 : Int) * 1099511627776 < ((-73616754791 : Int)+1) * 352788380860277857386 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345345308213469797827 rfl
  have hBridge5 : (rdn q11EdgeS004G002082P05AtanRatio) = N3.frac (-73616754791) 1099511627776 := root129_rdn_cert (-73616754791 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73616754791 : Int) * 1099511627776 = (-73616754791 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082P05AtanRatio) = q11EdgeS004G002082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082P05AtanUp_exact : rup q11EdgeS004G002082P05AtanRatio = q11EdgeS004G002082P05AtanUp := by
  have hBridge1 : q11EdgeS004G002082P05AtanRatio = N3.frac (-23620610342638928693) (352788380860277857386) := rfl
  have hInt2 : 0 < (352788380860277857386 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-73616754790 : Int)-1) * 352788380860277857386 < (-23620610342638928693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7443072646808059557 rfl
  have hInt4 : (-23620610342638928693 : Int) * 1099511627776 ≤ (-73616754790 : Int) * 352788380860277857386 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345345308213469797828 rfl
  have hBridge5 : (rup q11EdgeS004G002082P05AtanRatio) = N3.frac (-73616754790) 1099511627776 := root129_rup_cert (-73616754790 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P05AtanUp = N3.frac (-36808377395) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73616754790 : Int) * 549755813888 = (-36808377395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082P05AtanRatio) = q11EdgeS004G002082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082P05AtanH0 : Rat := ((8934161596615810238678075905263112842621025863564288601177711078811689266399631147931338816523366409375800731686310762033333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G002082P05AtanH1 : Rat := ((2460450518856944347147153726507809272661052070349783357104409878276215437701348627314417733276071547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G002082P05AtanH2 : Rat := ((1220517987796908498684973225412880352570724872969000352512925346365589489493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G002082P05AtanH3 : Rat := ((144186032693384330328083519122684617784480329282655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G002082P05AtanH4 : Rat := ((13249409176487296928684807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G002082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P05AtanP1 : Rat := ((5419426585958221453681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G002082P05AtanP2 : Rat := ((29370184520590783866710503373064528828449761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G002082P05AtanP3 : Rat := ((159169558825388314899439703472408701139128685774110646855097020241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G002082P05AtanP4 : Rat := ((862607738773550492753802164555140632932452832500415514210254803072788804684622500957121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G002082P05AtanP5 : Rat := ((4674839312762684076673877171660876011487772619681229236297014315459686808276035796455810848075639298468612401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G002082P05AtanP6 : Rat := ((25334948456668751203083134471245353907832925726417262683855023366961325691384794618903512250188395403514156364062085397037163698081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G002082P05AtanH6_exact : hsum (-q11EdgeS004G002082P05AtanDown ^ 2) 6 0 = q11EdgeS004G002082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge8 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (-5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082P05AtanH5_exact : hsum (-q11EdgeS004G002082P05AtanDown ^ 2) 5 1 = q11EdgeS004G002082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge8 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (-5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5419426585958221453681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH6)) = q11EdgeS004G002082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P05AtanDown ^ 2) 5 0 q11EdgeS004G002082P05AtanH6 q11EdgeS004G002082P05AtanH5 q11EdgeS004G002082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_232e725a1157c8c6 : q11EdgeS004G002082P05AtanH4 = N3.frac (13249409176487296928684807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanH4_exact : hsum (-q11EdgeS004G002082P05AtanDown ^ 2) 4 2 = q11EdgeS004G002082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge8 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (-5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P05AtanH4 = N3.frac (13249409176487296928684807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_232e725a1157c8c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5419426585958221453681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5419426585958221453681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH5) = N3.frac (-5419426585958221453681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5419426585958221453681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13249409176487296928684807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH5)) = N3.frac (13249409176487296928684807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13249409176487296928684807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13249409176487296928684807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH5)) = q11EdgeS004G002082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P05AtanDown ^ 2) 4 1 q11EdgeS004G002082P05AtanH5 q11EdgeS004G002082P05AtanH4 q11EdgeS004G002082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_84f08fb13e8c5955 : q11EdgeS004G002082P05AtanH3 = N3.frac (144186032693384330328083519122684617784480329282655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanH3_exact : hsum (-q11EdgeS004G002082P05AtanDown ^ 2) 3 3 = q11EdgeS004G002082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge8 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (-5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P05AtanH3 = N3.frac (144186032693384330328083519122684617784480329282655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_84f08fb13e8c5955
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P05AtanH4 = N3.frac (13249409176487296928684807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_232e725a1157c8c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5419426585958221453681 : Int) * (13249409176487296928684807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-71804200339294082011611330889628737350998924567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH4) = N3.frac (-71804200339294082011611330889628737350998924567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-71804200339294082011611330889628737350998924567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144186032693384330328083519122684617784480329282655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH4)) = N3.frac (144186032693384330328083519122684617784480329282655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144186032693384330328083519122684617784480329282655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144186032693384330328083519122684617784480329282655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH4)) = q11EdgeS004G002082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P05AtanDown ^ 2) 3 2 q11EdgeS004G002082P05AtanH4 q11EdgeS004G002082P05AtanH3 q11EdgeS004G002082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_790940916979825b : q11EdgeS004G002082P05AtanH2 = N3.frac (1220517987796908498684973225412880352570724872969000352512925346365589489493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanH2_exact : hsum (-q11EdgeS004G002082P05AtanDown ^ 2) 2 4 = q11EdgeS004G002082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge8 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (-5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P05AtanH2 = N3.frac (1220517987796908498684973225412880352570724872969000352512925346365589489493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_790940916979825b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P05AtanH3 = N3.frac (144186032693384330328083519122684617784480329282655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_84f08fb13e8c5955
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5419426585958221453681 : Int) * (144186032693384330328083519122684617784480329282655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-781405618902368343250388520392435779544293513160717093069550226039203055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH3) = N3.frac (-781405618902368343250388520392435779544293513160717093069550226039203055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-781405618902368343250388520392435779544293513160717093069550226039203055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220517987796908498684973225412880352570724872969000352512925346365589489493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH3)) = N3.frac (1220517987796908498684973225412880352570724872969000352512925346365589489493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220517987796908498684973225412880352570724872969000352512925346365589489493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220517987796908498684973225412880352570724872969000352512925346365589489493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH3)) = q11EdgeS004G002082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P05AtanDown ^ 2) 2 3 q11EdgeS004G002082P05AtanH3 q11EdgeS004G002082P05AtanH2 q11EdgeS004G002082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f60a6a3f9e08401f : q11EdgeS004G002082P05AtanH1 = N3.frac (2460450518856944347147153726507809272661052070349783357104409878276215437701348627314417733276071547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanH1_exact : hsum (-q11EdgeS004G002082P05AtanDown ^ 2) 1 5 = q11EdgeS004G002082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge8 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (-5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P05AtanH1 = N3.frac (2460450518856944347147153726507809272661052070349783357104409878276215437701348627314417733276071547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f60a6a3f9e08401f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P05AtanH2 = N3.frac (1220517987796908498684973225412880352570724872969000352512925346365589489493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_790940916979825b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5419426585958221453681 : Int) * (1220517987796908498684973225412880352570724872969000352512925346365589489493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6614507631706798019096344118023419705071652972150592184423178758448345575291207962103477135673733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH2) = N3.frac (-6614507631706798019096344118023419705071652972150592184423178758448345575291207962103477135673733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6614507631706798019096344118023419705071652972150592184423178758448345575291207962103477135673733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460450518856944347147153726507809272661052070349783357104409878276215437701348627314417733276071547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH2)) = N3.frac (2460450518856944347147153726507809272661052070349783357104409878276215437701348627314417733276071547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460450518856944347147153726507809272661052070349783357104409878276215437701348627314417733276071547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460450518856944347147153726507809272661052070349783357104409878276215437701348627314417733276071547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH2)) = q11EdgeS004G002082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P05AtanDown ^ 2) 1 4 q11EdgeS004G002082P05AtanH2 q11EdgeS004G002082P05AtanH1 q11EdgeS004G002082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dd4b89344e232ece : q11EdgeS004G002082P05AtanH0 = N3.frac (8934161596615810238678075905263112842621025863564288601177711078811689266399631147931338816523366409375800731686310762033333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanH0_exact : hsum (-q11EdgeS004G002082P05AtanDown ^ 2) 0 6 = q11EdgeS004G002082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge8 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (-5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P05AtanH0 = N3.frac (8934161596615810238678075905263112842621025863564288601177711078811689266399631147931338816523366409375800731686310762033333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd4b89344e232ece
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P05AtanH1 = N3.frac (2460450518856944347147153726507809272661052070349783357104409878276215437701348627314417733276071547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f60a6a3f9e08401f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5419426585958221453681 : Int) * (2460450518856944347147153726507809272661052070349783357104409878276215437701348627314417733276071547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13334230955328024479684025727323301931404708588970870780523591601654743888723591460382332592311176549603759199259302514507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH1) = N3.frac (-13334230955328024479684025727323301931404708588970870780523591601654743888723591460382332592311176549603759199259302514507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13334230955328024479684025727323301931404708588970870780523591601654743888723591460382332592311176549603759199259302514507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8934161596615810238678075905263112842621025863564288601177711078811689266399631147931338816523366409375800731686310762033333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH1)) = N3.frac (8934161596615810238678075905263112842621025863564288601177711078811689266399631147931338816523366409375800731686310762033333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8934161596615810238678075905263112842621025863564288601177711078811689266399631147931338816523366409375800731686310762033333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8934161596615810238678075905263112842621025863564288601177711078811689266399631147931338816523366409375800731686310762033333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P05AtanDown ^ 2)) * q11EdgeS004G002082P05AtanH1)) = q11EdgeS004G002082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P05AtanDown ^ 2) 0 5 q11EdgeS004G002082P05AtanH1 q11EdgeS004G002082P05AtanH0 q11EdgeS004G002082P05AtanH1_exact hBridge33
theorem q11EdgeS004G002082P05AtanP0_exact : (q11EdgeS004G002082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G002082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_853e62fce69111e0 : q11EdgeS004G002082P05AtanP1 = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanP1_exact : (q11EdgeS004G002082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G002082P05AtanP1 = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_853e62fce69111e0
  have hBridge2 : q11EdgeS004G002082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge10 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5419426585958221453681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P05AtanP0 * (q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5419426585958221453681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5419426585958221453681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P05AtanP0 * (q11EdgeS004G002082P05AtanDown ^ 2)) = q11EdgeS004G002082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05AtanDown ^ 2) 0 q11EdgeS004G002082P05AtanP0 q11EdgeS004G002082P05AtanP1 q11EdgeS004G002082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_41c913eaa92ffa53 : q11EdgeS004G002082P05AtanP2 = N3.frac (29370184520590783866710503373064528828449761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanP2_exact : (q11EdgeS004G002082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G002082P05AtanP2 = N3.frac (29370184520590783866710503373064528828449761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41c913eaa92ffa53
  have hBridge2 : q11EdgeS004G002082P05AtanP1 = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_853e62fce69111e0
  have hBridge3 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge10 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5419426585958221453681 : Int) * (5419426585958221453681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29370184520590783866710503373064528828449761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P05AtanP1 * (q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (29370184520590783866710503373064528828449761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29370184520590783866710503373064528828449761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29370184520590783866710503373064528828449761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P05AtanP1 * (q11EdgeS004G002082P05AtanDown ^ 2)) = q11EdgeS004G002082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05AtanDown ^ 2) 1 q11EdgeS004G002082P05AtanP1 q11EdgeS004G002082P05AtanP2 q11EdgeS004G002082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_69ab919b406a2e31 : q11EdgeS004G002082P05AtanP3 = N3.frac (159169558825388314899439703472408701139128685774110646855097020241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanP3_exact : (q11EdgeS004G002082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G002082P05AtanP3 = N3.frac (159169558825388314899439703472408701139128685774110646855097020241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69ab919b406a2e31
  have hBridge2 : q11EdgeS004G002082P05AtanP2 = N3.frac (29370184520590783866710503373064528828449761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41c913eaa92ffa53
  have hBridge3 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge10 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29370184520590783866710503373064528828449761 : Int) * (5419426585958221453681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (159169558825388314899439703472408701139128685774110646855097020241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P05AtanP2 * (q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (159169558825388314899439703472408701139128685774110646855097020241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159169558825388314899439703472408701139128685774110646855097020241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (159169558825388314899439703472408701139128685774110646855097020241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P05AtanP2 * (q11EdgeS004G002082P05AtanDown ^ 2)) = q11EdgeS004G002082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05AtanDown ^ 2) 2 q11EdgeS004G002082P05AtanP2 q11EdgeS004G002082P05AtanP3 q11EdgeS004G002082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_184bb9d773458c78 : q11EdgeS004G002082P05AtanP4 = N3.frac (862607738773550492753802164555140632932452832500415514210254803072788804684622500957121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanP4_exact : (q11EdgeS004G002082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G002082P05AtanP4 = N3.frac (862607738773550492753802164555140632932452832500415514210254803072788804684622500957121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_184bb9d773458c78
  have hBridge2 : q11EdgeS004G002082P05AtanP3 = N3.frac (159169558825388314899439703472408701139128685774110646855097020241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69ab919b406a2e31
  have hBridge3 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge10 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159169558825388314899439703472408701139128685774110646855097020241 : Int) * (5419426585958221453681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (862607738773550492753802164555140632932452832500415514210254803072788804684622500957121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P05AtanP3 * (q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (862607738773550492753802164555140632932452832500415514210254803072788804684622500957121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (862607738773550492753802164555140632932452832500415514210254803072788804684622500957121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (862607738773550492753802164555140632932452832500415514210254803072788804684622500957121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P05AtanP3 * (q11EdgeS004G002082P05AtanDown ^ 2)) = q11EdgeS004G002082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05AtanDown ^ 2) 3 q11EdgeS004G002082P05AtanP3 q11EdgeS004G002082P05AtanP4 q11EdgeS004G002082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1a08719f77e50836 : q11EdgeS004G002082P05AtanP5 = N3.frac (4674839312762684076673877171660876011487772619681229236297014315459686808276035796455810848075639298468612401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanP5_exact : (q11EdgeS004G002082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G002082P05AtanP5 = N3.frac (4674839312762684076673877171660876011487772619681229236297014315459686808276035796455810848075639298468612401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a08719f77e50836
  have hBridge2 : q11EdgeS004G002082P05AtanP4 = N3.frac (862607738773550492753802164555140632932452832500415514210254803072788804684622500957121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_184bb9d773458c78
  have hBridge3 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge10 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (862607738773550492753802164555140632932452832500415514210254803072788804684622500957121 : Int) * (5419426585958221453681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4674839312762684076673877171660876011487772619681229236297014315459686808276035796455810848075639298468612401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P05AtanP4 * (q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (4674839312762684076673877171660876011487772619681229236297014315459686808276035796455810848075639298468612401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4674839312762684076673877171660876011487772619681229236297014315459686808276035796455810848075639298468612401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4674839312762684076673877171660876011487772619681229236297014315459686808276035796455810848075639298468612401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P05AtanP4 * (q11EdgeS004G002082P05AtanDown ^ 2)) = q11EdgeS004G002082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05AtanDown ^ 2) 4 q11EdgeS004G002082P05AtanP4 q11EdgeS004G002082P05AtanP5 q11EdgeS004G002082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_271296a5ac116d98 : q11EdgeS004G002082P05AtanP6 = N3.frac (25334948456668751203083134471245353907832925726417262683855023366961325691384794618903512250188395403514156364062085397037163698081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanP6_exact : (q11EdgeS004G002082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G002082P05AtanP6 = N3.frac (25334948456668751203083134471245353907832925726417262683855023366961325691384794618903512250188395403514156364062085397037163698081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_271296a5ac116d98
  have hBridge2 : q11EdgeS004G002082P05AtanP5 = N3.frac (4674839312762684076673877171660876011487772619681229236297014315459686808276035796455810848075639298468612401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a08719f77e50836
  have hBridge3 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73616754791 : Int) * (-73616754791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5419426585958221453681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P05AtanDown ^ 2) = (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanDown) := pow_two q11EdgeS004G002082P05AtanDown
  have hBridge10 : (q11EdgeS004G002082P05AtanDown ^ 2) = N3.frac (5419426585958221453681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4674839312762684076673877171660876011487772619681229236297014315459686808276035796455810848075639298468612401 : Int) * (5419426585958221453681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (25334948456668751203083134471245353907832925726417262683855023366961325691384794618903512250188395403514156364062085397037163698081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P05AtanP5 * (q11EdgeS004G002082P05AtanDown ^ 2)) = N3.frac (25334948456668751203083134471245353907832925726417262683855023366961325691384794618903512250188395403514156364062085397037163698081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25334948456668751203083134471245353907832925726417262683855023366961325691384794618903512250188395403514156364062085397037163698081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (25334948456668751203083134471245353907832925726417262683855023366961325691384794618903512250188395403514156364062085397037163698081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P05AtanP5 * (q11EdgeS004G002082P05AtanDown ^ 2)) = q11EdgeS004G002082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P05AtanDown ^ 2) 5 q11EdgeS004G002082P05AtanP5 q11EdgeS004G002082P05AtanP6 q11EdgeS004G002082P05AtanP5_exact hBridge19
def q11EdgeS004G002082P05AtanSeries : QI := ⟨((-10336499255448811519249313659876043998583717187760475093388070494574420970889207809469734614242637118727976210986678183239981848893517666595897798035246603966079 : Rat) / (45045 * 2 ^ 520)), ((-10336499255308179430818880721766551966535223859091822405567482602501987074389501031266427545350958798302529762414410317553297247357881172189192178236386368416129 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G002082P05AtanShifted : QI := ⟨((5850713041676996036527122548956923052554007443142309410264301388469070947587815763227281476130876913701246952351720787705396011783301052538335614390876948341118560876497569713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1170142608338081551524347036025244315279061933067700685278502267375437867583488628366106271293522947987963944266713051658456688732639655431675429377152742834045144261332126531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G002082P05AtanPositive : QI := ⟨((3462131987354017834470246689547835376106824629718684626299054197959085563253451702155614918246454522309371420932857567223589154359306763649745325018570245994651839685097075901 : Rat) / (859165191650390625 * 2 ^ 520)), ((17310659936783500893519571018874816259642797435736416749529280258685551133318023319219269644998534720447788324300542483084264049019694014568073253248292699567409950618280163407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G002082P05AtanValue : QI := ⟨((1290829934459 : Rat) / 1099511627776), ((1290829934461 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a8fefe6368437ee7 : q11EdgeS004G002082P05AtanSeries.lo = N3.frac (-10336499255448811519249313659876043998583717187760475093388070494574420970889207809469734614242637118727976210986678183239981848893517666595897798035246603966079) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_600ae85d65f06ab2 : q11EdgeS004G002082P05AtanSeries.hi = N3.frac (-10336499255308179430818880721766551966535223859091822405567482602501987074389501031266427545350958798302529762414410317553297247357881172189192178236386368416129) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanSeries_exact : atser q11EdgeS004G002082P05AtanRatio = q11EdgeS004G002082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082P05AtanRatio q11EdgeS004G002082P05AtanDown q11EdgeS004G002082P05AtanUp q11EdgeS004G002082P05AtanH0 q11EdgeS004G002082P05AtanP6 q11EdgeS004G002082P05AtanSeries
    q11EdgeS004G002082P05AtanDown_exact q11EdgeS004G002082P05AtanUp_exact q11EdgeS004G002082P05AtanH0_exact q11EdgeS004G002082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P05AtanDown = N3.frac (-73616754791) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082P05AtanUp = N3.frac (-36808377395) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G002082P05AtanH0 = N3.frac (8934161596615810238678075905263112842621025863564288601177711078811689266399631147931338816523366409375800731686310762033333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd4b89344e232ece
  have hBridge7 : q11EdgeS004G002082P05AtanP6 = N3.frac (25334948456668751203083134471245353907832925726417262683855023366961325691384794618903512250188395403514156364062085397037163698081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_271296a5ac116d98
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-73616754791 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73616754790 rfl
  have hBridge11 : q11EdgeS004G002082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-73616754791 : Int) * (8934161596615810238678075905263112842621025863564288601177711078811689266399631147931338816523366409375800731686310762033333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-657703983521235157774551097905439924472595034738881255217255950303524204389028321630107216560340804080864445833829523300032228029448403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanH0) = N3.frac (-657703983521235157774551097905439924472595034738881255217255950303524204389028321630107216560340804080864445833829523300032228029448403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G002082P05AtanDown) = N3.frac (73616754791) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-73616754791) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (73616754791 : Int) * (25334948456668751203083134471245353907832925726417262683855023366961325691384794618903512250188395403514156364062085397037163698081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1865076688177207346029557353557348659030950107397775177946789809799167124202962966685716154610783747974253148750390665373786757875755734256071 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G002082P05AtanDown) * q11EdgeS004G002082P05AtanP6) = N3.frac (1865076688177207346029557353557348659030950107397775177946789809799167124202962966685716154610783747974253148750390665373786757875755734256071) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1865076688177207346029557353557348659030950107397775177946789809799167124202962966685716154610783747974253148750390665373786757875755734256071 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1865076688177207346029557353557348659030950107397775177946789809799167124202962966685716154610783747974253148750390665373786757875755734256071 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G002082P05AtanDown) * q11EdgeS004G002082P05AtanP6) / (13 : Rat)) = N3.frac (1865076688177207346029557353557348659030950107397775177946789809799167124202962966685716154610783747974253148750390665373786757875755734256071) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-657703983521235157774551097905439924472595034738881255217255950303524204389028321630107216560340804080864445833829523300032228029448403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1865076688177207346029557353557348659030950107397775177946789809799167124202962966685716154610783747974253148750390665373786757875755734256071 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10336499255448811519249313659876043998583717187760475093388070494574420970889207809469734614242637118727976210986678183239981848893517666595897798035246603966079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanH0) - (((-q11EdgeS004G002082P05AtanDown) * q11EdgeS004G002082P05AtanP6) / (13 : Rat))) = N3.frac (-10336499255448811519249313659876043998583717187760475093388070494574420970889207809469734614242637118727976210986678183239981848893517666595897798035246603966079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-657703983521235157774551097905439924472595034738881255217255950303524204389028321630107216560340804080864445833829523300032228029448403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1865076688177207346029557353557348659030950107397775177946789809799167124202962966685716154610783747974253148750390665373786757875755734256071 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10336499255448798594267864591829136013751257035334268008903826227992437799635825901241563887709277986715024758255304721665661008686206626253665719048008209394049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanH0) + (((-q11EdgeS004G002082P05AtanDown) * q11EdgeS004G002082P05AtanP6) / (13 : Rat))) = N3.frac (-10336499255448798594267864591829136013751257035334268008903826227992437799635825901241563887709277986715024758255304721665661008686206626253665719048008209394049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-36808377395 : Int) * 1099511627776 - (-73616754791 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G002082P05AtanUp - q11EdgeS004G002082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10336499255448798594267864591829136013751257035334268008903826227992437799635825901241563887709277986715024758255304721665661008686206626253665719048008209394049 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10336499255308179430818880721766551966535223859091822405567482602501987074389501031266427545350958798302529762414410317553297247357881172189192178236386368416129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanH0) + (((-q11EdgeS004G002082P05AtanDown) * q11EdgeS004G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P05AtanUp - q11EdgeS004G002082P05AtanDown)) = N3.frac (-10336499255308179430818880721766551966535223859091822405567482602501987074389501031266427545350958798302529762414410317553297247357881172189192178236386368416129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G002082P05AtanSeries.lo = N3.frac (-10336499255448811519249313659876043998583717187760475093388070494574420970889207809469734614242637118727976210986678183239981848893517666595897798035246603966079) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8fefe6368437ee7
  have hBridge53 : q11EdgeS004G002082P05AtanSeries.hi = N3.frac (-10336499255308179430818880721766551966535223859091822405567482602501987074389501031266427545350958798302529762414410317553297247357881172189192178236386368416129) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_600ae85d65f06ab2
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10336499255448811519249313659876043998583717187760475093388070494574420970889207809469734614242637118727976210986678183239981848893517666595897798035246603966079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10336499255448811519249313659876043998583717187760475093388070494574420970889207809469734614242637118727976210986678183239981848893517666595897798035246603966079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanH0) - (((-q11EdgeS004G002082P05AtanDown) * q11EdgeS004G002082P05AtanP6) / (13 : Rat))) = q11EdgeS004G002082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10336499255308179430818880721766551966535223859091822405567482602501987074389501031266427545350958798302529762414410317553297247357881172189192178236386368416129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10336499255308179430818880721766551966535223859091822405567482602501987074389501031266427545350958798302529762414410317553297247357881172189192178236386368416129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G002082P05AtanDown * q11EdgeS004G002082P05AtanH0) + (((-q11EdgeS004G002082P05AtanDown) * q11EdgeS004G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P05AtanUp - q11EdgeS004G002082P05AtanDown)) = q11EdgeS004G002082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ee311119551e05ca : q11EdgeS004G002082P05AtanShifted.lo = N3.frac (5850713041676996036527122548956923052554007443142309410264301388469070947587815763227281476130876913701246952351720787705396011783301052538335614390876948341118560876497569713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_109c219c4c6191c7 : q11EdgeS004G002082P05AtanShifted.hi = N3.frac (1170142608338081551524347036025244315279061933067700685278502267375437867583488628366106271293522947987963944266713051658456688732639655431675429377152742834045144261332126531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanShifted_exact : atanS q11EdgeS004G002082P05AtanReduced = q11EdgeS004G002082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082P05AtanReduced q11EdgeS004G002082P05AtanRatio q11EdgeS004G002082P05AtanIndex q11EdgeS004G002082P05AtanSeries q11EdgeS004G002082P05AtanShifted
    q11EdgeS004G002082P05AtanIndex_exact q11EdgeS004G002082P05AtanRatio_exact q11EdgeS004G002082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082P05AtanSeries.lo = N3.frac (-10336499255448811519249313659876043998583717187760475093388070494574420970889207809469734614242637118727976210986678183239981848893517666595897798035246603966079) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8fefe6368437ee7
  have hBridge9 : q11EdgeS004G002082P05AtanSeries.hi = N3.frac (-10336499255308179430818880721766551966535223859091822405567482602501987074389501031266427545350958798302529762414410317553297247357881172189192178236386368416129) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_600ae85d65f06ab2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10336499255448811519249313659876043998583717187760475093388070494574420970889207809469734614242637118727976210986678183239981848893517666595897798035246603966079 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5850713041676996036527122548956923052554007443142309410264301388469070947587815763227281476130876913701246952351720787705396011783301052538335614390876948341118560876497569713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G002082P05AtanSeries.lo) = N3.frac (5850713041676996036527122548956923052554007443142309410264301388469070947587815763227281476130876913701246952351720787705396011783301052538335614390876948341118560876497569713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10336499255308179430818880721766551966535223859091822405567482602501987074389501031266427545350958798302529762414410317553297247357881172189192178236386368416129 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1170142608338081551524347036025244315279061933067700685278502267375437867583488628366106271293522947987963944266713051658456688732639655431675429377152742834045144261332126531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G002082P05AtanSeries.hi) = N3.frac (1170142608338081551524347036025244315279061933067700685278502267375437867583488628366106271293522947987963944266713051658456688732639655431675429377152742834045144261332126531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082P05AtanShifted.lo = N3.frac (5850713041676996036527122548956923052554007443142309410264301388469070947587815763227281476130876913701246952351720787705396011783301052538335614390876948341118560876497569713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee311119551e05ca
  have hBridge21 : q11EdgeS004G002082P05AtanShifted.hi = N3.frac (1170142608338081551524347036025244315279061933067700685278502267375437867583488628366106271293522947987963944266713051658456688732639655431675429377152742834045144261332126531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_109c219c4c6191c7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5850713041676996036527122548956923052554007443142309410264301388469070947587815763227281476130876913701246952351720787705396011783301052538335614390876948341118560876497569713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5850713041676996036527122548956923052554007443142309410264301388469070947587815763227281476130876913701246952351720787705396011783301052538335614390876948341118560876497569713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G002082P05AtanSeries.lo) = q11EdgeS004G002082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1170142608338081551524347036025244315279061933067700685278502267375437867583488628366106271293522947987963944266713051658456688732639655431675429377152742834045144261332126531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1170142608338081551524347036025244315279061933067700685278502267375437867583488628366106271293522947987963944266713051658456688732639655431675429377152742834045144261332126531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G002082P05AtanSeries.hi) = q11EdgeS004G002082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e57de4f98a766534 : q11EdgeS004G002082P05AtanPositive.lo = N3.frac (3462131987354017834470246689547835376106824629718684626299054197959085563253451702155614918246454522309371420932857567223589154359306763649745325018570245994651839685097075901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40565e86af00dd62 : q11EdgeS004G002082P05AtanPositive.hi = N3.frac (17310659936783500893519571018874816259642797435736416749529280258685551133318023319219269644998534720447788324300542483084264049019694014568073253248292699567409950618280163407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P05AtanPositive_exact : atanP q11EdgeS004G002082P05AtanMagnitude = q11EdgeS004G002082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082P05AtanMagnitude q11EdgeS004G002082P05AtanReduced q11EdgeS004G002082P05AtanShifted q11EdgeS004G002082P05AtanPositive
    q11EdgeS004G002082P05AtanReduced_exact q11EdgeS004G002082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P05AtanMagnitude = N3.frac (145839474412638928693) (61109432035000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61109432035000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61109432034999999999 rfl
  have hInt7 : (1 : Int) * 61109432035000000000 < (145839474412638928693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84730042377638928692 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082P05AtanShifted.lo = N3.frac (5850713041676996036527122548956923052554007443142309410264301388469070947587815763227281476130876913701246952351720787705396011783301052538335614390876948341118560876497569713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee311119551e05ca
  have hBridge24 : q11EdgeS004G002082P05AtanShifted.hi = N3.frac (1170142608338081551524347036025244315279061933067700685278502267375437867583488628366106271293522947987963944266713051658456688732639655431675429377152742834045144261332126531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_109c219c4c6191c7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1170142608338081551524347036025244315279061933067700685278502267375437867583488628366106271293522947987963944266713051658456688732639655431675429377152742834045144261332126531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3462131987354017834470246689547835376106824629718684626299054197959085563253451702155614918246454522309371420932857567223589154359306763649745325018570245994651839685097075901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P05AtanShifted.hi) = N3.frac (3462131987354017834470246689547835376106824629718684626299054197959085563253451702155614918246454522309371420932857567223589154359306763649745325018570245994651839685097075901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5850713041676996036527122548956923052554007443142309410264301388469070947587815763227281476130876913701246952351720787705396011783301052538335614390876948341118560876497569713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17310659936783500893519571018874816259642797435736416749529280258685551133318023319219269644998534720447788324300542483084264049019694014568073253248292699567409950618280163407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P05AtanShifted.lo) = N3.frac (17310659936783500893519571018874816259642797435736416749529280258685551133318023319219269644998534720447788324300542483084264049019694014568073253248292699567409950618280163407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082P05AtanPositive.lo = N3.frac (3462131987354017834470246689547835376106824629718684626299054197959085563253451702155614918246454522309371420932857567223589154359306763649745325018570245994651839685097075901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e57de4f98a766534
  have hBridge46 : q11EdgeS004G002082P05AtanPositive.hi = N3.frac (17310659936783500893519571018874816259642797435736416749529280258685551133318023319219269644998534720447788324300542483084264049019694014568073253248292699567409950618280163407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40565e86af00dd62
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3462131987354017834470246689547835376106824629718684626299054197959085563253451702155614918246454522309371420932857567223589154359306763649745325018570245994651839685097075901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3462131987354017834470246689547835376106824629718684626299054197959085563253451702155614918246454522309371420932857567223589154359306763649745325018570245994651839685097075901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P05AtanShifted.hi) = q11EdgeS004G002082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17310659936783500893519571018874816259642797435736416749529280258685551133318023319219269644998534720447788324300542483084264049019694014568073253248292699567409950618280163407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17310659936783500893519571018874816259642797435736416749529280258685551133318023319219269644998534720447788324300542483084264049019694014568073253248292699567409950618280163407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P05AtanShifted.lo) = q11EdgeS004G002082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082P05AtanValue_exact : atanI q11EdgeS004G002082P05AtanArgument = q11EdgeS004G002082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082P05AtanArgument q11EdgeS004G002082P05AtanMagnitude q11EdgeS004G002082P05AtanPositive q11EdgeS004G002082P05AtanValue
    q11EdgeS004G002082P05AtanMagnitude_exact q11EdgeS004G002082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P05AtanArgument = N3.frac (145839474412638928693) (61109432035000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61109432035000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61109432034999999999 rfl
  have hInt7 : (0 : Int) * 61109432035000000000 ≤ (145839474412638928693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145839474412638928693 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P05AtanPositive.lo = N3.frac (3462131987354017834470246689547835376106824629718684626299054197959085563253451702155614918246454522309371420932857567223589154359306763649745325018570245994651839685097075901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e57de4f98a766534
  have hBridge10 : q11EdgeS004G002082P05AtanPositive.hi = N3.frac (17310659936783500893519571018874816259642797435736416749529280258685551133318023319219269644998534720447788324300542483084264049019694014568073253248292699567409950618280163407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40565e86af00dd62
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1290829934459 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3462131987354017834470246689547835376106824629718684626299054197959085563253451702155614918246454522309371420932857567223589154359306763649745325018570245994651839685097075901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1154961518679959607222941805682792292833164489222286661381136330535769703672131435505429958599557282576019508545116560318563170842785429580082515733326016954081172486331826176 rfl
  have hInt13 : (3462131987354017834470246689547835376106824629718684626299054197959085563253451702155614918246454522309371420932857567223589154359306763649745325018570245994651839685097075901 : Int) * 1099511627776 < ((1290829934459 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1794036079973674603471940792189191783398808330057910407464360862982037233508839870988908067576849772601214305185402307653640655579402721021661154771942821445918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G002082P05AtanPositive.lo) = N3.frac (1290829934459) 1099511627776 := root129_rdn_cert (1290829934459 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1290829934461 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17310659936783500893519571018874816259642797435736416749529280258685551133318023319219269644998534720447788324300542483084264049019694014568073253248292699567409950618280163407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5776162973208306333845342649358474540995299787863568127529360904948763987370999386318150450849214761469249984053817697068689383999521438858136811498589524605000089241839992831 rfl
  have hInt17 : (17310659936783500893519571018874816259642797435736416749529280258685551133318023319219269644998534720447788324300542483084264049019694014568073253248292699567409950618280163407 : Int) * 1099511627776 ≤ (1290829934461 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8968825020059864719629070340001445840164564308537417216698125062640270698533857146153539680032820514416919084598776642792329748111419314150581541027754667394999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G002082P05AtanPositive.hi) = N3.frac (1290829934461) 1099511627776 := root129_rup_cert (1290829934461 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082P05AtanValue.lo = N3.frac (1290829934459) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G002082P05AtanValue.hi = N3.frac (1290829934461) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1290829934459 : Int) * 1099511627776 = (1290829934459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082P05AtanPositive.lo) = q11EdgeS004G002082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1290829934461 : Int) * 1099511627776 = (1290829934461 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082P05AtanPositive.hi) = q11EdgeS004G002082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082P05 : EV := ⟨⟨((-88801295561 : Rat) / 549755813888), ((-177602591119 : Rat) / 1099511627776)⟩, ⟨((53522317613 : Rat) / 137438953472), ((428178540905 : Rat) / 1099511627776)⟩, ⟨((1290829934459 : Rat) / 1099511627776), ((1290829934461 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G002082P05AtU_exact : edge q11EdgeS004G002082P05U q11EdgeS004G002082Y = q11EdgeS004G002082P05 := by
  refine q11Edge082_exact q11EdgeS004G002082P05U q11EdgeS004G002082Y q11EdgeS004G002082P05LogArgument q11EdgeS004G002082P05AtanArgument q11EdgeS004G002082P05LogValue q11EdgeS004G002082P05AtanValue q11EdgeS004G002082P05
    q11EdgeS004G002082P05LogArgument_exact q11EdgeS004G002082P05AtanArgument_exact q11EdgeS004G002082P05LogValue_exact q11EdgeS004G002082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P05U = N3.frac (145839474412638928693) (107121074509716222500) := rfl
  have hBridge5 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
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
  have hInt17 : 0 < (107121074509716222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107121074509716222499 rfl
  have hInt18 : (0 : Int) * 107121074509716222500 ≤ (145839474412638928693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145839474412638928693 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082P05LogValue.lo = N3.frac (53522317613) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G002082P05LogValue.hi = N3.frac (428178540905) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (53522317613 : Int) * (137438953472 : Int) = (53522317613 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.lo) = N3.frac (53522317613) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (428178540905 : Int) * (1099511627776 : Int) = (428178540905 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.hi) = N3.frac (428178540905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082P05AtanValue.lo = N3.frac (1290829934459) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G002082P05AtanValue.hi = N3.frac (1290829934461) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((53522317613 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-83916635859 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.lo) - (1 : Rat)) = N3.frac (-83916635859) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14722608375411533116101099520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (145839474412638928693 : Int) * (-83916635859 : Int) * (14722608375411533116101099520000 : Int) = (-12238358068153368886378347802287 : Int) * 107121074509716222500 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.lo) - (1 : Rat))) = N3.frac (-12238358068153368886378347802287) (14722608375411533116101099520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (1290829934459 : Int) * (368065209385288327902527488 : Int) = (246505887964268015606453125 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082P05AtanValue.lo) = N3.frac (246505887964268015606453125) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14722608375411533116101099520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14722608375411533116101099520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12238358068153368886378347802287 : Int) * 368065209385288327902527488 + (246505887964268015606453125 : Int) * 14722608375411533116101099520000) * (14722608375411533116101099520000 : Int) = (-2378122549582648262120222802287 : Int) * 14722608375411533116101099520000 * 368065209385288327902527488 := rfl
  have hBridge57 : ((q11EdgeS004G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P05AtanValue.lo)) = N3.frac (-2378122549582648262120222802287) (14722608375411533116101099520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((428178540905 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-671333086871 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.hi) - (1 : Rat)) = N3.frac (-671333086871) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (145839474412638928693 : Int) * (-671333086871 : Int) * (117780867003292264928808796160000 : Int) = (-97906864545081111616614143489603 : Int) * 107121074509716222500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.hi) - (1 : Rat))) = N3.frac (-97906864545081111616614143489603) (117780867003292264928808796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (1290829934461 : Int) * (368065209385288327902527488 : Int) = (246505887964649949556671875 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082P05AtanValue.hi) = N3.frac (246505887964649949556671875) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-97906864545081111616614143489603 : Int) * 368065209385288327902527488 + (246505887964649949556671875 : Int) * 117780867003292264928808796160000) * (117780867003292264928808796160000 : Int) = (-19024980396393127758479143489603 : Int) * 117780867003292264928808796160000 * 368065209385288327902527488 := rfl
  have hBridge77 : ((q11EdgeS004G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P05AtanValue.hi)) = N3.frac (-19024980396393127758479143489603) (117780867003292264928808796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14722608375411533116101099520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-177602591122 : Int) * 14722608375411533116101099520000 ≤ (-2378122549582648262120222802287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5118334373402438514818875916288 rfl
  have hInt80 : (-2378122549582648262120222802287 : Int) * 1099511627776 < ((-177602591122 : Int)+1) * 14722608375411533116101099520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9604274002009094601282223603711 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P05AtanValue.lo))) = N3.frac (-177602591122) 1099511627776 := root129_rdn_cert (-177602591122 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (117780867003292264928808796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-177602591119 : Int)-1) * 117780867003292264928808796160000 < (-19024980396393127758479143489603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100118201064611288664238637187071 rfl
  have hInt84 : (-19024980396393127758479143489603 : Int) * 1099511627776 ≤ (-177602591119 : Int) * 117780867003292264928808796160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17662665938680976264570158972928 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P05AtanValue.hi))) = N3.frac (-177602591119) 1099511627776 := root129_rup_cert (-177602591119 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082P05.g.lo = N3.frac (-88801295561) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-177602591122 : Int) * 549755813888 = (-88801295561 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P05AtanValue.lo))) = q11EdgeS004G002082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082P05.g.hi = N3.frac (-177602591119) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-177602591119 : Int) * 1099511627776 = (-177602591119 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P05AtanValue.hi))) = q11EdgeS004G002082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082P05.l.lo = N3.frac (53522317613) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (53522317613 : Int) * 137438953472 = (53522317613 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.lo) = q11EdgeS004G002082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082P05.l.hi = N3.frac (428178540905) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (428178540905 : Int) * 1099511627776 = (428178540905 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P05LogValue.hi) = q11EdgeS004G002082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082P05.a.lo = N3.frac (1290829934459) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1290829934459 : Int) * 1099511627776 = (1290829934459 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G002082P05AtanValue.lo = q11EdgeS004G002082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082P05.a.hi = N3.frac (1290829934461) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1290829934461 : Int) * 1099511627776 = (1290829934461 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G002082P05AtanValue.hi = q11EdgeS004G002082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082P05_exact : edge (q11EdgeS004G002082X - pinnedEdge 5) q11EdgeS004G002082Y = q11EdgeS004G002082P05 := by
  rw [q11EdgeS004G002082P05U_exact]
  exact q11EdgeS004G002082P05AtU_exact

end Li2Lean.P0.Q11Data
end
