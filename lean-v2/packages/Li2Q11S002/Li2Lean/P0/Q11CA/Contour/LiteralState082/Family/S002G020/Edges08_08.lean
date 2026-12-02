/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G020.Coordinates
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
def q11EdgeS002G020082P08U : Rat := ((1435059176519990541911 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082P08LogArgument : Rat := ((2108274216642155812381201414348895447531921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082P08AtanArgument : Rat := ((1435059176519990541911 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082P08U_exact : q11EdgeS002G020082X - pinnedEdge 8 = q11EdgeS002G020082P08U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 32 - (40 : Int) * 1257456665819175445000) * (1257456665819175445000 : Int) = (1435059176519990541911 : Int) * 1257456665819175445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G020082X - pinnedEdge 8) = N3.frac (1435059176519990541911) (1257456665819175445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082P08U = N3.frac (1435059176519990541911) (1257456665819175445000) := rfl
  have hInt9 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1435059176519990541911 : Int) * 1257456665819175445000 = (1435059176519990541911 : Int) * 1257456665819175445000 := rfl
  have hBridge12 : (q11EdgeS002G020082X - pinnedEdge 8) = q11EdgeS002G020082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082P08LogArgument_exact : q11EdgeS002G020082P08U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082P08LogArgument := by
  have hBridge1 : q11EdgeS002G020082P08U = N3.frac (1435059176519990541911) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1435059176519990541911 : Int) * (1435059176519990541911 : Int) * (1581197266413077471910230259690948025000000 : Int) = (2059394840114233373475576414348895447531921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082P08U * q11EdgeS002G020082P08U) = N3.frac (2059394840114233373475576414348895447531921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08U ^ 2) = (q11EdgeS002G020082P08U * q11EdgeS002G020082P08U) := pow_two q11EdgeS002G020082P08U
  have hBridge8 : (q11EdgeS002G020082P08U ^ 2) = N3.frac (2059394840114233373475576414348895447531921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2059394840114233373475576414348895447531921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (2108274216642155812381201414348895447531921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082P08U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (2108274216642155812381201414348895447531921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082P08LogArgument = N3.frac (2108274216642155812381201414348895447531921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2108274216642155812381201414348895447531921 : Int) * 1581197266413077471910230259690948025000000 = (2108274216642155812381201414348895447531921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082P08U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082P08AtanArgument_exact : q11EdgeS002G020082P08U / q11EdgeS002G020082Y = q11EdgeS002G020082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G020082P08U = N3.frac (1435059176519990541911) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1435059176519990541911 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (1435059176519990541911 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082P08U / q11EdgeS002G020082Y) = N3.frac (1435059176519990541911) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082P08AtanArgument = N3.frac (1435059176519990541911) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1435059176519990541911 : Int) * 221086807675000000000 = (1435059176519990541911 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082P08U / q11EdgeS002G020082Y) = q11EdgeS002G020082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082P08LogK : Int := 1
def q11EdgeS002G020082P08LogDown : Rat := ((45813227755 : Rat) / 68719476736)
def q11EdgeS002G020082P08LogUp : Rat := ((733011644081 : Rat) / 1099511627776)
def q11EdgeS002G020082P08LogY : Rat := ((-22906248981 : Rat) / 114532704491)
theorem q11EdgeS002G020082P08LogK_exact : logRed q11EdgeS002G020082P08LogArgument = q11EdgeS002G020082P08LogK := by
  have hBridge1 : q11EdgeS002G020082P08LogArgument = N3.frac (2108274216642155812381201414348895447531921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-76159115236124177444176630281175536773519 : Int) * 2108274216642155812381201414348895447531921 + (101546026182322653862044643687598212029284 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082P08LogArgument.num = (2108274216642155812381201414348895447531921 : Int) ∧ q11EdgeS002G020082P08LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (-76159115236124177444176630281175536773519) (101546026182322653862044643687598212029284) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2108274216642155812381201414348895447531921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2108274216642155812381201414348895447531921 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2108274216642155812381201414348895447531921 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2108274216642155812381201414348895447531921 : Int) * 1 * (1581197266413077471910230259690948025000000 : Int) = (2108274216642155812381201414348895447531921 : Int) * 1581197266413077471910230259690948025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082P08LogArgument / pow2z (0 : Int)) = N3.frac (2108274216642155812381201414348895447531921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt41 : (4 : Int) * 1581197266413077471910230259690948025000000 < (2108274216642155812381201414348895447531921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33584274157549502683204282894242595762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G020082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G020082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2108274216642155812381201414348895447531921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G020082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G020082P08LogDown_exact : rdn (q11EdgeS002G020082P08LogArgument / pow2z q11EdgeS002G020082P08LogK) = q11EdgeS002G020082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P08LogArgument = N3.frac (2108274216642155812381201414348895447531921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3162394532826154943820460519381896050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2108274216642155812381201414348895447531921 : Int) * 1 * (3162394532826154943820460519381896050000000 : Int) = (2108274216642155812381201414348895447531921 : Int) * 1581197266413077471910230259690948025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P08LogArgument / pow2z q11EdgeS002G020082P08LogK) = N3.frac (2108274216642155812381201414348895447531921) (3162394532826154943820460519381896050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3162394532826154943820460519381896050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733011644080 : Int) * 3162394532826154943820460519381896050000000 ≤ (2108274216642155812381201414348895447531921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1884641978418620058413147705300576430237696 rfl
  have hInt18 : (2108274216642155812381201414348895447531921 : Int) * 1099511627776 < ((733011644080 : Int)+1) * 3162394532826154943820460519381896050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277752554407534885407312814081319619762303 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082P08LogArgument / pow2z q11EdgeS002G020082P08LogK)) = N3.frac (733011644080) 1099511627776 := root129_rdn_cert (733011644080 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P08LogDown = N3.frac (45813227755) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733011644080 : Int) * 68719476736 = (45813227755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082P08LogArgument / pow2z q11EdgeS002G020082P08LogK)) = q11EdgeS002G020082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P08LogUp_exact : rup (q11EdgeS002G020082P08LogArgument / pow2z q11EdgeS002G020082P08LogK) = q11EdgeS002G020082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P08LogArgument = N3.frac (2108274216642155812381201414348895447531921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3162394532826154943820460519381896050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2108274216642155812381201414348895447531921 : Int) * 1 * (3162394532826154943820460519381896050000000 : Int) = (2108274216642155812381201414348895447531921 : Int) * 1581197266413077471910230259690948025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P08LogArgument / pow2z q11EdgeS002G020082P08LogK) = N3.frac (2108274216642155812381201414348895447531921) (3162394532826154943820460519381896050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3162394532826154943820460519381896050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733011644081 : Int)-1) * 3162394532826154943820460519381896050000000 < (2108274216642155812381201414348895447531921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1884641978418620058413147705300576430237695 rfl
  have hInt18 : (2108274216642155812381201414348895447531921 : Int) * 1099511627776 ≤ (733011644081 : Int) * 3162394532826154943820460519381896050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1277752554407534885407312814081319619762304 rfl
  have hBridge19 : (rup (q11EdgeS002G020082P08LogArgument / pow2z q11EdgeS002G020082P08LogK)) = N3.frac (733011644081) 1099511627776 := root129_rup_cert (733011644081 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P08LogUp = N3.frac (733011644081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733011644081 : Int) * 1099511627776 = (733011644081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082P08LogArgument / pow2z q11EdgeS002G020082P08LogK)) = q11EdgeS002G020082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P08LogY_exact : logCoordinate q11EdgeS002G020082P08LogDown = q11EdgeS002G020082P08LogY := by
  have hBridge1 : q11EdgeS002G020082P08LogDown = N3.frac (45813227755) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45813227755 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-22906248981 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082P08LogDown - (1 : Rat)) = N3.frac (-22906248981) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((45813227755 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (114532704491 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082P08LogDown + (1 : Rat)) = N3.frac (114532704491) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-22906248981 : Int) * 68719476736 * (114532704491 : Int) = (-22906248981 : Int) * 68719476736 * (114532704491 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082P08LogDown - (1 : Rat)) / (q11EdgeS002G020082P08LogDown + (1 : Rat))) = N3.frac (-22906248981) (114532704491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082P08LogDown = ((q11EdgeS002G020082P08LogDown - (1 : Rat)) / (q11EdgeS002G020082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082P08LogDown = N3.frac (-22906248981) (114532704491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt23 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-22906248981 : Int) * 114532704491 = (-22906248981 : Int) * 114532704491 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082P08LogDown = q11EdgeS002G020082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082P08LogH0 : Rat := ((1968604651101224084989101189238404529526664621561898931308492819405537678598613232954521151875820573931393668316 : Rat) / 1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005)
def q11EdgeS002G020082P08LogH1 : Rat := ((151707089402765445843709002616812766180049986746427933713309763362520806995368635959422853 : Rat) / 444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815)
def q11EdgeS002G020082P08LogH2 : Rat := ((2323799485960285415786038404797160043984990745554049990407664556256 : Rat) / 11286183316305031512734841592121838527180334949212095352311980792205)
def q11EdgeS002G020082P08LogH3 : Rat := ((177603619489195617863141418870843940938577781 : Rat) / 1204525792049423004336616277148962189926291927)
def q11EdgeS002G020082P08LogH4 : Rat := ((13547037323606010827740 : Rat) / 118059663582204584121729)
def q11EdgeS002G020082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P08LogP1 : Rat := ((524696242379563538361 : Rat) / 13117740398022731569081)
def q11EdgeS002G020082P08LogP2 : Rat := ((275306146767233688500547558377122318566321 : Rat) / 172075113149917572048088039592708884275184561)
def q11EdgeS002G020082P08LogP3 : Rat := ((144452100712764140291539919085780807069655210533619043406139881 : Rat) / 2257236663261006302546968318424367705436066989842419070462396158441)
def q11EdgeS002G020082P08LogP4 : Rat := ((75793474447821616313548067143186362906853720616529342237257318349073700824875475041 : Rat) / 29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721)
def q11EdgeS002G020082P08LogP5 : Rat := ((39768551239663466512173777872905985709994563988178508609668398887709930720461086703836355635772701547801 : Rat) / 388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401)
def q11EdgeS002G020082P08LogP6 : Rat := ((20866409400330554247647826777080234932500893654607835402086116265720020731811022721195486835784794886543818411657368938694161 : Rat) / 5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481)
theorem q11EdgeS002G020082P08LogH6_exact : hsum (q11EdgeS002G020082P08LogY ^ 2) 6 0 = q11EdgeS002G020082P08LogH6 := by
  have hBridge1 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt2 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge6 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge8 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082P08LogH5_exact : hsum (q11EdgeS002G020082P08LogY ^ 2) 5 1 = q11EdgeS002G020082P08LogH5 := by
  have hBridge1 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt2 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge6 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge8 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524696242379563538361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13117740398022731569081 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH6)) = q11EdgeS002G020082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 5 0 q11EdgeS002G020082P08LogH6 q11EdgeS002G020082P08LogH5 q11EdgeS002G020082P08LogH6_exact hBridge32
theorem q11EdgeS002G020082P08LogH4_exact : hsum (q11EdgeS002G020082P08LogY ^ 2) 4 2 = q11EdgeS002G020082P08LogH4 := by
  have hBridge1 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt2 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge6 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge8 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P08LogH4 = N3.frac (13547037323606010827740) (118059663582204584121729) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524696242379563538361 : Int) * (1 : Int) * (13117740398022731569081 : Int) = (47699658398142139851 : Int) * 13117740398022731569081 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH5) = N3.frac (47699658398142139851) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118059663582204584121729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13117740398022731569081 + (47699658398142139851 : Int) * 9) * (118059663582204584121729 : Int) = (13547037323606010827740 : Int) * 9 * 13117740398022731569081 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH5)) = N3.frac (13547037323606010827740) (118059663582204584121729) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118059663582204584121729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118059663582204584121729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13547037323606010827740 : Int) * 118059663582204584121729 = (13547037323606010827740 : Int) * 118059663582204584121729 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH5)) = q11EdgeS002G020082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 4 1 q11EdgeS002G020082P08LogH5 q11EdgeS002G020082P08LogH4 q11EdgeS002G020082P08LogH5_exact hBridge32
theorem q11EdgeS002G020082P08LogH3_exact : hsum (q11EdgeS002G020082P08LogY ^ 2) 3 3 = q11EdgeS002G020082P08LogH3 := by
  have hBridge1 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt2 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge6 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge8 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P08LogH3 = N3.frac (177603619489195617863141418870843940938577781) (1204525792049423004336616277148962189926291927) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P08LogH4 = N3.frac (13547037323606010827740) (118059663582204584121729) := rfl
  have hInt19 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118059663582204584121729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172075113149917572048088039592708884275184561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524696242379563538361 : Int) * (13547037323606010827740 : Int) * (172075113149917572048088039592708884275184561 : Int) = (789786619896863687864768468305008094770460 : Int) * 13117740398022731569081 * 118059663582204584121729 := rfl
  have hBridge23 : ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH4) = N3.frac (789786619896863687864768468305008094770460) (172075113149917572048088039592708884275184561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172075113149917572048088039592708884275184561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1204525792049423004336616277148962189926291927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172075113149917572048088039592708884275184561 + (789786619896863687864768468305008094770460 : Int) * 7) * (1204525792049423004336616277148962189926291927 : Int) = (177603619489195617863141418870843940938577781 : Int) * 7 * 172075113149917572048088039592708884275184561 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH4)) = N3.frac (177603619489195617863141418870843940938577781) (1204525792049423004336616277148962189926291927) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1204525792049423004336616277148962189926291927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1204525792049423004336616277148962189926291927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177603619489195617863141418870843940938577781 : Int) * 1204525792049423004336616277148962189926291927 = (177603619489195617863141418870843940938577781 : Int) * 1204525792049423004336616277148962189926291927 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH4)) = q11EdgeS002G020082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 3 2 q11EdgeS002G020082P08LogH4 q11EdgeS002G020082P08LogH3 q11EdgeS002G020082P08LogH4_exact hBridge32
theorem q11EdgeS002G020082P08LogH2_exact : hsum (q11EdgeS002G020082P08LogY ^ 2) 2 4 = q11EdgeS002G020082P08LogH2 := by
  have hBridge1 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt2 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge6 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge8 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P08LogH2 = N3.frac (2323799485960285415786038404797160043984990745554049990407664556256) (11286183316305031512734841592121838527180334949212095352311980792205) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P08LogH3 = N3.frac (177603619489195617863141418870843940938577781) (1204525792049423004336616277148962189926291927) := rfl
  have hInt19 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1204525792049423004336616277148962189926291927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2257236663261006302546968318424367705436066989842419070462396158441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524696242379563538361 : Int) * (177603619489195617863141418870843940938577781 : Int) * (2257236663261006302546968318424367705436066989842419070462396158441 : Int) = (13312564539855822647814017274558467709784751142326183989053679563 : Int) * 13117740398022731569081 * 1204525792049423004336616277148962189926291927 := rfl
  have hBridge23 : ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH3) = N3.frac (13312564539855822647814017274558467709784751142326183989053679563) (2257236663261006302546968318424367705436066989842419070462396158441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2257236663261006302546968318424367705436066989842419070462396158441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11286183316305031512734841592121838527180334949212095352311980792205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2257236663261006302546968318424367705436066989842419070462396158441 + (13312564539855822647814017274558467709784751142326183989053679563 : Int) * 5) * (11286183316305031512734841592121838527180334949212095352311980792205 : Int) = (2323799485960285415786038404797160043984990745554049990407664556256 : Int) * 5 * 2257236663261006302546968318424367705436066989842419070462396158441 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH3)) = N3.frac (2323799485960285415786038404797160043984990745554049990407664556256) (11286183316305031512734841592121838527180334949212095352311980792205) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11286183316305031512734841592121838527180334949212095352311980792205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11286183316305031512734841592121838527180334949212095352311980792205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2323799485960285415786038404797160043984990745554049990407664556256 : Int) * 11286183316305031512734841592121838527180334949212095352311980792205 = (2323799485960285415786038404797160043984990745554049990407664556256 : Int) * 11286183316305031512734841592121838527180334949212095352311980792205 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH3)) = q11EdgeS002G020082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 2 3 q11EdgeS002G020082P08LogH3 q11EdgeS002G020082P08LogH2 q11EdgeS002G020082P08LogH3_exact hBridge32
theorem q11EdgeS002G020082P08LogH1_exact : hsum (q11EdgeS002G020082P08LogY ^ 2) 1 5 = q11EdgeS002G020082P08LogH1 := by
  have hBridge1 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt2 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge6 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge8 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P08LogH1 = N3.frac (151707089402765445843709002616812766180049986746427933713309763362520806995368635959422853) (444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P08LogH2 = N3.frac (2323799485960285415786038404797160043984990745554049990407664556256) (11286183316305031512734841592121838527180334949212095352311980792205) := rfl
  have hInt19 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11286183316305031512734841592121838527180334949212095352311980792205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148049222827784676620980300512606893768913210392300108553293646509329410822031953063813605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524696242379563538361 : Int) * (2323799485960285415786038404797160043984990745554049990407664556256 : Int) * (148049222827784676620980300512606893768913210392300108553293646509329410822031953063813605 : Int) = (1219288858326923074242900701401957470378925451375941720005372284397132057778894298536416 : Int) * 13117740398022731569081 * 11286183316305031512734841592121838527180334949212095352311980792205 := rfl
  have hBridge23 : ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH2) = N3.frac (1219288858326923074242900701401957470378925451375941720005372284397132057778894298536416) (148049222827784676620980300512606893768913210392300108553293646509329410822031953063813605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148049222827784676620980300512606893768913210392300108553293646509329410822031953063813605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148049222827784676620980300512606893768913210392300108553293646509329410822031953063813605 + (1219288858326923074242900701401957470378925451375941720005372284397132057778894298536416 : Int) * 3) * (444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815 : Int) = (151707089402765445843709002616812766180049986746427933713309763362520806995368635959422853 : Int) * 3 * 148049222827784676620980300512606893768913210392300108553293646509329410822031953063813605 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH2)) = N3.frac (151707089402765445843709002616812766180049986746427933713309763362520806995368635959422853) (444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151707089402765445843709002616812766180049986746427933713309763362520806995368635959422853 : Int) * 444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815 = (151707089402765445843709002616812766180049986746427933713309763362520806995368635959422853 : Int) * 444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH2)) = q11EdgeS002G020082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 1 4 q11EdgeS002G020082P08LogH2 q11EdgeS002G020082P08LogH1 q11EdgeS002G020082P08LogH2_exact hBridge32
theorem q11EdgeS002G020082P08LogH0_exact : hsum (q11EdgeS002G020082P08LogY ^ 2) 0 6 = q11EdgeS002G020082P08LogH0 := by
  have hBridge1 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt2 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge6 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge8 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P08LogH0 = N3.frac (1968604651101224084989101189238404529526664621561898931308492819405537678598613232954521151875820573931393668316) (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P08LogH1 = N3.frac (151707089402765445843709002616812766180049986746427933713309763362520806995368635959422853) (444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815) := rfl
  have hInt19 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (524696242379563538361 : Int) * (151707089402765445843709002616812766180049986746427933713309763362520806995368635959422853 : Int) * (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 : Int) = (26533379917323844496603617299197911485854861725845490106841359605312588873201077789407505287446355368028521311 : Int) * 13117740398022731569081 * 444147668483354029862940901537820681306739631176900325659880939527988232466095859191440815 := rfl
  have hBridge23 : ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH1) = N3.frac (26533379917323844496603617299197911485854861725845490106841359605312588873201077789407505287446355368028521311) (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 + (26533379917323844496603617299197911485854861725845490106841359605312588873201077789407505287446355368028521311 : Int) * 1) * (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 : Int) = (1968604651101224084989101189238404529526664621561898931308492819405537678598613232954521151875820573931393668316 : Int) * 1 * 1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH1)) = N3.frac (1968604651101224084989101189238404529526664621561898931308492819405537678598613232954521151875820573931393668316) (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1968604651101224084989101189238404529526664621561898931308492819405537678598613232954521151875820573931393668316 : Int) * 1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 = (1968604651101224084989101189238404529526664621561898931308492819405537678598613232954521151875820573931393668316 : Int) * 1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P08LogY ^ 2) * q11EdgeS002G020082P08LogH1)) = q11EdgeS002G020082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 0 5 q11EdgeS002G020082P08LogH1 q11EdgeS002G020082P08LogH0 q11EdgeS002G020082P08LogH1_exact hBridge32
theorem q11EdgeS002G020082P08LogP0_exact : (q11EdgeS002G020082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P08LogP0 := by
  have hBridge1 : q11EdgeS002G020082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082P08LogP1_exact : (q11EdgeS002G020082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P08LogP1 := by
  have hBridge1 : q11EdgeS002G020082P08LogP1 = N3.frac (524696242379563538361) (13117740398022731569081) := rfl
  have hBridge2 : q11EdgeS002G020082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt4 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge8 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge10 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (524696242379563538361 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 1 * 13117740398022731569081 := rfl
  have hBridge15 : (q11EdgeS002G020082P08LogP0 * (q11EdgeS002G020082P08LogY ^ 2)) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (524696242379563538361 : Int) * 13117740398022731569081 = (524696242379563538361 : Int) * 13117740398022731569081 := rfl
  have hBridge19 : (q11EdgeS002G020082P08LogP0 * (q11EdgeS002G020082P08LogY ^ 2)) = q11EdgeS002G020082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 0 q11EdgeS002G020082P08LogP0 q11EdgeS002G020082P08LogP1 q11EdgeS002G020082P08LogP0_exact hBridge19
theorem q11EdgeS002G020082P08LogP2_exact : (q11EdgeS002G020082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P08LogP2 := by
  have hBridge1 : q11EdgeS002G020082P08LogP2 = N3.frac (275306146767233688500547558377122318566321) (172075113149917572048088039592708884275184561) := rfl
  have hBridge2 : q11EdgeS002G020082P08LogP1 = N3.frac (524696242379563538361) (13117740398022731569081) := rfl
  have hBridge3 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt4 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge8 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge10 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge9.trans hBridge8
  have hInt11 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172075113149917572048088039592708884275184561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (524696242379563538361 : Int) * (524696242379563538361 : Int) * (172075113149917572048088039592708884275184561 : Int) = (275306146767233688500547558377122318566321 : Int) * 13117740398022731569081 * 13117740398022731569081 := rfl
  have hBridge15 : (q11EdgeS002G020082P08LogP1 * (q11EdgeS002G020082P08LogY ^ 2)) = N3.frac (275306146767233688500547558377122318566321) (172075113149917572048088039592708884275184561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (172075113149917572048088039592708884275184561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (172075113149917572048088039592708884275184561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (275306146767233688500547558377122318566321 : Int) * 172075113149917572048088039592708884275184561 = (275306146767233688500547558377122318566321 : Int) * 172075113149917572048088039592708884275184561 := rfl
  have hBridge19 : (q11EdgeS002G020082P08LogP1 * (q11EdgeS002G020082P08LogY ^ 2)) = q11EdgeS002G020082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 1 q11EdgeS002G020082P08LogP1 q11EdgeS002G020082P08LogP2 q11EdgeS002G020082P08LogP1_exact hBridge19
theorem q11EdgeS002G020082P08LogP3_exact : (q11EdgeS002G020082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P08LogP3 := by
  have hBridge1 : q11EdgeS002G020082P08LogP3 = N3.frac (144452100712764140291539919085780807069655210533619043406139881) (2257236663261006302546968318424367705436066989842419070462396158441) := rfl
  have hBridge2 : q11EdgeS002G020082P08LogP2 = N3.frac (275306146767233688500547558377122318566321) (172075113149917572048088039592708884275184561) := rfl
  have hBridge3 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt4 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge8 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge10 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge9.trans hBridge8
  have hInt11 : (172075113149917572048088039592708884275184561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2257236663261006302546968318424367705436066989842419070462396158441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (275306146767233688500547558377122318566321 : Int) * (524696242379563538361 : Int) * (2257236663261006302546968318424367705436066989842419070462396158441 : Int) = (144452100712764140291539919085780807069655210533619043406139881 : Int) * 172075113149917572048088039592708884275184561 * 13117740398022731569081 := rfl
  have hBridge15 : (q11EdgeS002G020082P08LogP2 * (q11EdgeS002G020082P08LogY ^ 2)) = N3.frac (144452100712764140291539919085780807069655210533619043406139881) (2257236663261006302546968318424367705436066989842419070462396158441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2257236663261006302546968318424367705436066989842419070462396158441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2257236663261006302546968318424367705436066989842419070462396158441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144452100712764140291539919085780807069655210533619043406139881 : Int) * 2257236663261006302546968318424367705436066989842419070462396158441 = (144452100712764140291539919085780807069655210533619043406139881 : Int) * 2257236663261006302546968318424367705436066989842419070462396158441 := rfl
  have hBridge19 : (q11EdgeS002G020082P08LogP2 * (q11EdgeS002G020082P08LogY ^ 2)) = q11EdgeS002G020082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 2 q11EdgeS002G020082P08LogP2 q11EdgeS002G020082P08LogP3 q11EdgeS002G020082P08LogP2_exact hBridge19
theorem q11EdgeS002G020082P08LogP4_exact : (q11EdgeS002G020082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P08LogP4 := by
  have hBridge1 : q11EdgeS002G020082P08LogP4 = N3.frac (75793474447821616313548067143186362906853720616529342237257318349073700824875475041) (29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721) := rfl
  have hBridge2 : q11EdgeS002G020082P08LogP3 = N3.frac (144452100712764140291539919085780807069655210533619043406139881) (2257236663261006302546968318424367705436066989842419070462396158441) := rfl
  have hBridge3 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt4 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge8 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge10 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge9.trans hBridge8
  have hInt11 : (2257236663261006302546968318424367705436066989842419070462396158441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144452100712764140291539919085780807069655210533619043406139881 : Int) * (524696242379563538361 : Int) * (29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721 : Int) = (75793474447821616313548067143186362906853720616529342237257318349073700824875475041 : Int) * 2257236663261006302546968318424367705436066989842419070462396158441 * 13117740398022731569081 := rfl
  have hBridge15 : (q11EdgeS002G020082P08LogP3 * (q11EdgeS002G020082P08LogY ^ 2)) = N3.frac (75793474447821616313548067143186362906853720616529342237257318349073700824875475041) (29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75793474447821616313548067143186362906853720616529342237257318349073700824875475041 : Int) * 29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721 = (75793474447821616313548067143186362906853720616529342237257318349073700824875475041 : Int) * 29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721 := rfl
  have hBridge19 : (q11EdgeS002G020082P08LogP3 * (q11EdgeS002G020082P08LogY ^ 2)) = q11EdgeS002G020082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 3 q11EdgeS002G020082P08LogP3 q11EdgeS002G020082P08LogP4 q11EdgeS002G020082P08LogP3_exact hBridge19
theorem q11EdgeS002G020082P08LogP5_exact : (q11EdgeS002G020082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P08LogP5 := by
  have hBridge1 : q11EdgeS002G020082P08LogP5 = N3.frac (39768551239663466512173777872905985709994563988178508609668398887709930720461086703836355635772701547801) (388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401) := rfl
  have hBridge2 : q11EdgeS002G020082P08LogP4 = N3.frac (75793474447821616313548067143186362906853720616529342237257318349073700824875475041) (29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721) := rfl
  have hBridge3 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt4 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge8 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge10 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge9.trans hBridge8
  have hInt11 : (29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75793474447821616313548067143186362906853720616529342237257318349073700824875475041 : Int) * (524696242379563538361 : Int) * (388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401 : Int) = (39768551239663466512173777872905985709994563988178508609668398887709930720461086703836355635772701547801 : Int) * 29609844565556935324196060102521378753782642078460021710658729301865882164406390612762721 * 13117740398022731569081 := rfl
  have hBridge15 : (q11EdgeS002G020082P08LogP4 * (q11EdgeS002G020082P08LogY ^ 2)) = N3.frac (39768551239663466512173777872905985709994563988178508609668398887709930720461086703836355635772701547801) (388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39768551239663466512173777872905985709994563988178508609668398887709930720461086703836355635772701547801 : Int) * 388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401 = (39768551239663466512173777872905985709994563988178508609668398887709930720461086703836355635772701547801 : Int) * 388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401 := rfl
  have hBridge19 : (q11EdgeS002G020082P08LogP4 * (q11EdgeS002G020082P08LogY ^ 2)) = q11EdgeS002G020082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 4 q11EdgeS002G020082P08LogP4 q11EdgeS002G020082P08LogP5 q11EdgeS002G020082P08LogP4_exact hBridge19
theorem q11EdgeS002G020082P08LogP6_exact : (q11EdgeS002G020082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P08LogP6 := by
  have hBridge1 : q11EdgeS002G020082P08LogP6 = N3.frac (20866409400330554247647826777080234932500893654607835402086116265720020731811022721195486835784794886543818411657368938694161) (5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481) := rfl
  have hBridge2 : q11EdgeS002G020082P08LogP5 = N3.frac (39768551239663466512173777872905985709994563988178508609668398887709930720461086703836355635772701547801) (388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401) := rfl
  have hBridge3 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hInt4 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge8 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge10 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge9.trans hBridge8
  have hInt11 : (388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39768551239663466512173777872905985709994563988178508609668398887709930720461086703836355635772701547801 : Int) * (524696242379563538361 : Int) * (5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481 : Int) = (20866409400330554247647826777080234932500893654607835402086116265720020731811022721195486835784794886543818411657368938694161 : Int) * 388414254236780048098499514387841323608161951967210688240330291960045017945082431033022729317674843712673029401 * 13117740398022731569081 := rfl
  have hBridge15 : (q11EdgeS002G020082P08LogP5 * (q11EdgeS002G020082P08LogY ^ 2)) = N3.frac (20866409400330554247647826777080234932500893654607835402086116265720020731811022721195486835784794886543818411657368938694161) (5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20866409400330554247647826777080234932500893654607835402086116265720020731811022721195486835784794886543818411657368938694161 : Int) * 5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481 = (20866409400330554247647826777080234932500893654607835402086116265720020731811022721195486835784794886543818411657368938694161 : Int) * 5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481 := rfl
  have hBridge19 : (q11EdgeS002G020082P08LogP5 * (q11EdgeS002G020082P08LogY ^ 2)) = q11EdgeS002G020082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08LogY ^ 2) 5 q11EdgeS002G020082P08LogP5 q11EdgeS002G020082P08LogP6 q11EdgeS002G020082P08LogP5_exact hBridge19
def q11EdgeS002G020082P08LogPositive : QI := ⟨((316315620359 : Rat) / 1099511627776), ((158157812057 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082P08LogPositive_exact : logPos q11EdgeS002G020082P08LogArgument q11EdgeS002G020082P08LogK = q11EdgeS002G020082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082P08LogArgument q11EdgeS002G020082P08LogK q11EdgeS002G020082P08LogDown q11EdgeS002G020082P08LogUp q11EdgeS002G020082P08LogY q11EdgeS002G020082P08LogH0 q11EdgeS002G020082P08LogP6 q11EdgeS002G020082P08LogPositive
    q11EdgeS002G020082P08LogDown_exact q11EdgeS002G020082P08LogUp_exact q11EdgeS002G020082P08LogY_exact q11EdgeS002G020082P08LogH0_exact q11EdgeS002G020082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P08LogDown = N3.frac (45813227755) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G020082P08LogUp = N3.frac (733011644081) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082P08LogY = N3.frac (-22906248981) (114532704491) := rfl
  have hBridge7 : q11EdgeS002G020082P08LogH0 = N3.frac (1968604651101224084989101189238404529526664621561898931308492819405537678598613232954521151875820573931393668316) (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005) := rfl
  have hBridge8 : q11EdgeS002G020082P08LogP6 = N3.frac (20866409400330554247647826777080234932500893654607835402086116265720020731811022721195486835784794886543818411657368938694161) (5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (45813227755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45813227754 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (114532704491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114532704490 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-22906248981 : Int) * 1 < (0 : Int) * 114532704491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22906248980 rfl
  have hBridge16 : q11EdgeS002G020082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G020082P08LogY) = N3.frac (22906248981) (114532704491) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-22906248981) (114532704491))
  have hInt18 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-22906248981 : Int) * (1968604651101224084989101189238404529526664621561898931308492819405537678598613232954521151875820573931393668316 : Int) * (222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455 : Int) = (-45093348283279274724634256512098091920535945899980998023710152641153914476156589875377615754498461260154821378773226985996 : Int) * 114532704491 * 1942071271183900240492497571939206618040809759836053441201651459800225089725412155165113646588374218563365147005 := rfl
  have hBridge22 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogH0) = N3.frac (-45093348283279274724634256512098091920535945899980998023710152641153914476156589875377615754498461260154821378773226985996) (222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-45093348283279274724634256512098091920535945899980998023710152641153914476156589875377615754498461260154821378773226985996 : Int) * (222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455 : Int) = (-90186696566558549449268513024196183841071891799961996047420305282307828952313179750755231508996922520309642757546453971992 : Int) * 1 * 222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogH0)) = N3.frac (-90186696566558549449268513024196183841071891799961996047420305282307828952313179750755231508996922520309642757546453971992) (222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (583557570249175383865873659419321771220066402031247937973327504516145707981333379136536173675343442693786012795290002365763956857356315825910171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22906248981 : Int) * (20866409400330554247647826777080234932500893654607835402086116265720020731811022721195486835784794886543818411657368938694161 : Int) * (583557570249175383865873659419321771220066402031247937973327504516145707981333379136536173675343442693786012795290002365763956857356315825910171 : Int) = (477971169063450579298348253759358645577839199057450095633650825985896750119345113491951967433994372205188351103875645773104176876899941 : Int) * 114532704491 * 5095117353969681559834298625663121915112329328320880626094142657314033756158789413219219654367948847161795192042689947080994375550481 := rfl
  have hBridge32 : ((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) = N3.frac (477971169063450579298348253759358645577839199057450095633650825985896750119345113491951967433994372205188351103875645773104176876899941) (583557570249175383865873659419321771220066402031247937973327504516145707981333379136536173675343442693786012795290002365763956857356315825910171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (114532704491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-22906248981 : Int) * (-22906248981 : Int) * (13117740398022731569081 : Int) = (524696242379563538361 : Int) * 114532704491 * 114532704491 := rfl
  have hBridge37 : (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) = N3.frac (524696242379563538361) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G020082P08LogY ^ 2) = (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogY) := pow_two q11EdgeS002G020082P08LogY
  have hBridge39 : (q11EdgeS002G020082P08LogY ^ 2) = N3.frac (524696242379563538361) (13117740398022731569081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13117740398022731569081 - (524696242379563538361 : Int) * 1) * (13117740398022731569081 : Int) = (12593044155643168030720 : Int) * 1 * 13117740398022731569081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2)) = N3.frac (12593044155643168030720) (13117740398022731569081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (583557570249175383865873659419321771220066402031247937973327504516145707981333379136536173675343442693786012795290002365763956857356315825910171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13117740398022731569081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (560215862376374110422843820418658048125509862781996930489088356080578070828885000310495523690469284282543153840551574576819678707934998057451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12593044155643168030720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (477971169063450579298348253759358645577839199057450095633650825985896750119345113491951967433994372205188351103875645773104176876899941 : Int) * 13117740398022731569081 * (560215862376374110422843820418658048125509862781996930489088356080578070828885000310495523690469284282543153840551574576819678707934998057451520 : Int) = (477971169063450579298348253759358645577839199057450095633650825985896750119345113491951967433994372205188351103875645773104176876899941 : Int) * 583557570249175383865873659419321771220066402031247937973327504516145707981333379136536173675343442693786012795290002365763956857356315825910171 * (12593044155643168030720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) / ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2))) = N3.frac (477971169063450579298348253759358645577839199057450095633650825985896750119345113491951967433994372205188351103875645773104176876899941) (560215862376374110422843820418658048125509862781996930489088356080578070828885000310495523690469284282543153840551574576819678707934998057451520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (560215862376374110422843820418658048125509862781996930489088356080578070828885000310495523690469284282543153840551574576819678707934998057451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (477971169063450579298348253759358645577839199057450095633650825985896750119345113491951967433994372205188351103875645773104176876899941 : Int) * (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 : Int) = (477971169063450579298348253759358645577839199057450095633650825985896750119345113491951967433994372205188351103875645773104176876899941 : Int) * 1 * 560215862376374110422843820418658048125509862781996930489088356080578070828885000310495523690469284282543153840551574576819678707934998057451520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) / ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2)))) = N3.frac (477971169063450579298348253759358645577839199057450095633650825985896750119345113491951967433994372205188351103875645773104176876899941) (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G020082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G020082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G020082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G020082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733011644081 : Int) * 68719476736 - (45813227755 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G020082P08LogUp - q11EdgeS002G020082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733011644080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (45813227755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (733011644080 : Int) = (1 : Int) * 1099511627776 * (45813227755 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G020082P08LogUp - q11EdgeS002G020082P08LogDown) / q11EdgeS002G020082P08LogDown) = N3.frac (1) (733011644080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (56021586237637411042284382041865804812550986278199693048908835608057807082888500031049552369046928428254315384055157457681967870793499805745152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-90186696566558549449268513024196183841071891799961996047420305282307828952313179750755231508996922520309642757546453971992 : Int) * 280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 - (477971169063450579298348253759358645577839199057450095633650825985896750119345113491951967433994372205188351103875645773104176876899941 : Int) * 222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455) * (56021586237637411042284382041865804812550986278199693048908835608057807082888500031049552369046928428254315384055157457681967870793499805745152 : Int) = (-22714501137879512005395015152104868683059544460333942564490536155377004632843958063745230570371196441593923643797398750174494205157739708891873 : Int) * 222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455 * 280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) / ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2))))) = N3.frac (-22714501137879512005395015152104868683059544460333942564490536155377004632843958063745230570371196441593923643797398750174494205157739708891873) (56021586237637411042284382041865804812550986278199693048908835608057807082888500031049552369046928428254315384055157457681967870793499805745152) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G020082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (56021586237637411042284382041865804812550986278199693048908835608057807082888500031049552369046928428254315384055157457681967870793499805745152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22714501137879512005395015152104868683059544460333942564490536155377004632843958063745230570371196441593923643797398750174494205157739708891873 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 56021586237637411042284382041865804812550986278199693048908835608057807082888500031049552369046928428254315384055157457681967870793499805745152) * (26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000 : Int) = (7685043055169436340775630014125727002205746940791349337511669964512601705753015571907603459593323228196008252927478179437637086949235738174364964252309098667 : Int) * 56021586237637411042284382041865804812550986278199693048908835608057807082888500031049552369046928428254315384055157457681967870793499805745152 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) / ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2))))) + ((q11EdgeS002G020082P08LogK : Rat) * L2.lo)) = N3.frac (7685043055169436340775630014125727002205746940791349337511669964512601705753015571907603459593323228196008252927478179437637086949235738174364964252309098667) (26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-90186696566558549449268513024196183841071891799961996047420305282307828952313179750755231508996922520309642757546453971992 : Int) * 280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 + (477971169063450579298348253759358645577839199057450095633650825985896750119345113491951967433994372205188351103875645773104176876899941 : Int) * 222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455) * (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 : Int) = (-113572504733455221900073917163827835896580431145991314707552489509583371192426290080035925867952047339980873808610291543121179479580344790659483 : Int) * 222430675002966369961151056709448165401059573601651389388832390586477946096804590700705400597137674690840946940452438699455 * 280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) / ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2))))) = N3.frac (-113572504733455221900073917163827835896580431145991314707552489509583371192426290080035925867952047339980873808610291543121179479580344790659483) (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733011644080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-113572504733455221900073917163827835896580431145991314707552489509583371192426290080035925867952047339980873808610291543121179479580344790659483 : Int) * 733011644080 + (1 : Int) * 280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760) * (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 : Int) = (-113572504733073088910167939059039443664947262648149414870605770449976172574348521664711515241087169172102759735007632031982413686117303191450011 : Int) * 280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 * 733011644080 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) / ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2))))) + ((q11EdgeS002G020082P08LogUp - q11EdgeS002G020082P08LogDown) / q11EdgeS002G020082P08LogDown)) = N3.frac (-113572504733073088910167939059039443664947262648149414870605770449976172574348521664711515241087169172102759735007632031982413686117303191450011) (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G020082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-113572504733073088910167939059039443664947262648149414870605770449976172574348521664711515241087169172102759735007632031982413686117303191450011 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760) * (26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000 : Int) = (7685043146371644966291305046996314046498376331863587017556765909708739043925528850111083860268453646594112562564986224732525480026291778012942600909448638293 : Int) * 280107931188187055211421910209329024062754931390998465244544178040289035414442500155247761845234642141271576920275787288409839353967499028725760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) / ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2))))) + ((q11EdgeS002G020082P08LogUp - q11EdgeS002G020082P08LogDown) / q11EdgeS002G020082P08LogDown)) + ((q11EdgeS002G020082P08LogK : Rat) * L2.hi)) = N3.frac (7685043146371644966291305046996314046498376331863587017556765909708739043925528850111083860268453646594112562564986224732525480026291778012942600909448638293) (26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316315620359 : Int) * 26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000 ≤ (7685043055169436340775630014125727002205746940791349337511669964512601705753015571907603459593323228196008252927478179437637086949235738174364964252309098667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7247376561392736838055047500666931684158379563665689245680384584161581281260178204353826320510039825195174192864633942061387431735962376160427842048561774592 rfl
  have hInt115 : (7685043055169436340775630014125727002205746940791349337511669964512601705753015571907603459593323228196008252927478179437637086949235738174364964252309098667 : Int) * 1099511627776 < ((316315620359 : Int)+1) * 26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19465797418193583582345754177926610802295147065877468831992972238833512580743386645046480557125405020125677793093063667688391254212170999839572157951438225407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) / ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2))))) + ((q11EdgeS002G020082P08LogK : Rat) * L2.lo))) = N3.frac (316315620359) 1099511627776 := root129_rdn_cert (316315620359 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316315624114 : Int)-1) * 26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000 < (7685043146371644966291305046996314046498376331863587017556765909708739043925528850111083860268453646594112562564986224732525480026291778012942600909448638293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3881119801433341448427013083393989794555145847795581448601123342291078938360409850427143371041698372894014294146481945795016143330070433603010268203076026367 rfl
  have hInt119 : (7685043146371644966291305046996314046498376331863587017556765909708739043925528850111083860268453646594112562564986224732525480026291778012942600909448638293 : Int) * 1099511627776 ≤ (316315624114 : Int) * 26713173979586320420400801678593542486453526629543158077673356822995093862003564849400306877635444845320851985957697609749778685948133376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22832054178152978971973788595199552691898380781747576629072233480704014923643154998973163506593746472426837691811215663954762542618062942396989731796923973632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) / ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2))))) + ((q11EdgeS002G020082P08LogUp - q11EdgeS002G020082P08LogDown) / q11EdgeS002G020082P08LogDown)) + ((q11EdgeS002G020082P08LogK : Rat) * L2.hi))) = N3.frac (316315624114) 1099511627776 := root129_rup_cert (316315624114 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G020082P08LogPositive.lo = N3.frac (316315620359) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G020082P08LogPositive.hi = N3.frac (158157812057) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316315620359 : Int) * 1099511627776 = (316315620359 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) / ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2))))) + ((q11EdgeS002G020082P08LogK : Rat) * L2.lo))) = q11EdgeS002G020082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316315624114 : Int) * 549755813888 = (158157812057 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G020082P08LogY * q11EdgeS002G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P08LogY) * q11EdgeS002G020082P08LogP6) / ((1 : Rat) - (q11EdgeS002G020082P08LogY ^ 2))))) + ((q11EdgeS002G020082P08LogUp - q11EdgeS002G020082P08LogDown) / q11EdgeS002G020082P08LogDown)) + ((q11EdgeS002G020082P08LogK : Rat) * L2.hi))) = q11EdgeS002G020082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G020082P08LogValue : QI := ⟨((316315620359 : Rat) / 1099511627776), ((158157812057 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082P08LogValue_exact : logI q11EdgeS002G020082P08LogArgument = q11EdgeS002G020082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082P08LogArgument q11EdgeS002G020082P08LogK q11EdgeS002G020082P08LogPositive q11EdgeS002G020082P08LogValue q11EdgeS002G020082P08LogK_exact q11EdgeS002G020082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P08LogArgument = N3.frac (2108274216642155812381201414348895447531921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (2108274216642155812381201414348895447531921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2108274216642155812381201414348895447531920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P08LogPositive.lo = N3.frac (316315620359) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G020082P08LogPositive.hi = N3.frac (158157812057) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G020082P08LogValue.lo = N3.frac (316315620359) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G020082P08LogValue.hi = N3.frac (158157812057) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316315620359 : Int) * 1099511627776 = (316315620359 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G020082P08LogPositive.lo = q11EdgeS002G020082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158157812057 : Int) * 549755813888 = (158157812057 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G020082P08LogPositive.hi = q11EdgeS002G020082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082P08AtanMagnitude : Rat := ((1435059176519990541911 : Rat) / 221086807675000000000)
def q11EdgeS002G020082P08AtanReduced : Rat := ((221086807675000000000 : Rat) / 1435059176519990541911)
def q11EdgeS002G020082P08AtanRatio : Rat := ((-550711945819990541911 : Rat) / 5961323513754962167644)
def q11EdgeS002G020082P08AtanDown : Rat := ((-6348361511 : Rat) / 68719476736)
def q11EdgeS002G020082P08AtanUp : Rat := ((-101573784175 : Rat) / 1099511627776)
def q11EdgeS002G020082P08AtanIndex : Nat := 1
theorem q11EdgeS002G020082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082P08AtanArgument = q11EdgeS002G020082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082P08AtanArgument = N3.frac (1435059176519990541911) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (1435059176519990541911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1435059176519990541911 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082P08AtanMagnitude = N3.frac (1435059176519990541911) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1435059176519990541911 : Int) * 221086807675000000000 = (1435059176519990541911 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082P08AtanArgument = q11EdgeS002G020082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082P08AtanMagnitude = q11EdgeS002G020082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G020082P08AtanMagnitude = N3.frac (1435059176519990541911) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (1435059176519990541911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1213972368844990541910 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1435059176519990541911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1435059176519990541911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (1435059176519990541911 : Int) = (221086807675000000000 : Int) * 1 * (1435059176519990541911 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082P08AtanMagnitude) = N3.frac (221086807675000000000) (1435059176519990541911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082P08AtanReduced = N3.frac (221086807675000000000) (1435059176519990541911) := rfl
  have hInt14 : (1435059176519990541911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1435059176519990541911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 1435059176519990541911 = (221086807675000000000 : Int) * 1435059176519990541911 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082P08AtanMagnitude) = q11EdgeS002G020082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082P08AtanIndex_exact : atIdx q11EdgeS002G020082P08AtanReduced = q11EdgeS002G020082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G020082P08AtanReduced = N3.frac (221086807675000000000) (1435059176519990541911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1435059176519990541911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1435059176519990541910 rfl
  have hInt12 : (1 : Int) * 1435059176519990541911 ≤ (221086807675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333635284880009458089 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G020082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1435059176519990541911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1435059176519990541910 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (221086807675000000000 : Int) * 8 < (3 : Int) * 1435059176519990541911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2536483068159971625732 rfl
  have hBridge25 : q11EdgeS002G020082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G020082P08AtanIndex]
theorem q11EdgeS002G020082P08AtanRatio_exact : (q11EdgeS002G020082P08AtanReduced - (q11EdgeS002G020082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082P08AtanReduced * ((q11EdgeS002G020082P08AtanIndex : Rat) / 4)) = q11EdgeS002G020082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G020082P08AtanReduced = N3.frac (221086807675000000000) (1435059176519990541911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G020082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G020082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G020082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1435059176519990541911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5740236706079962167644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 4 - (1 : Int) * 1435059176519990541911) * (5740236706079962167644 : Int) = (-550711945819990541911 : Int) * 1435059176519990541911 * 4 := rfl
  have hBridge16 : (q11EdgeS002G020082P08AtanReduced - ((q11EdgeS002G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-550711945819990541911) (5740236706079962167644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1435059176519990541911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1435059176519990541911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (1 : Int) * (1435059176519990541911 : Int) = (55271701918750000000 : Int) * 1435059176519990541911 * 4 := rfl
  have hBridge22 : (q11EdgeS002G020082P08AtanReduced * ((q11EdgeS002G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (55271701918750000000) (1435059176519990541911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1435059176519990541911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1435059176519990541911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1435059176519990541911 + (55271701918750000000 : Int) * 1) * (1435059176519990541911 : Int) = (1490330878438740541911 : Int) * 1 * 1435059176519990541911 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082P08AtanReduced * ((q11EdgeS002G020082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1490330878438740541911) (1435059176519990541911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5740236706079962167644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1435059176519990541911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5961323513754962167644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1490330878438740541911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-550711945819990541911 : Int) * 1435059176519990541911 * (5961323513754962167644 : Int) = (-550711945819990541911 : Int) * 5740236706079962167644 * (1490330878438740541911 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P08AtanReduced - ((q11EdgeS002G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P08AtanReduced * ((q11EdgeS002G020082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-550711945819990541911) (5961323513754962167644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082P08AtanRatio = N3.frac (-550711945819990541911) (5961323513754962167644) := rfl
  have hInt35 : (5961323513754962167644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5961323513754962167644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-550711945819990541911 : Int) * 5961323513754962167644 = (-550711945819990541911 : Int) * 5961323513754962167644 := rfl
  have hBridge38 : ((q11EdgeS002G020082P08AtanReduced - ((q11EdgeS002G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P08AtanReduced * ((q11EdgeS002G020082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082P08AtanDown_exact : rdn q11EdgeS002G020082P08AtanRatio = q11EdgeS002G020082P08AtanDown := by
  have hBridge1 : q11EdgeS002G020082P08AtanRatio = N3.frac (-550711945819990541911) (5961323513754962167644) := rfl
  have hInt2 : 0 < (5961323513754962167644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-101573784176 : Int) * 5961323513754962167644 ≤ (-550711945819990541911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5234374747828826681408 rfl
  have hInt4 : (-550711945819990541911 : Int) * 1099511627776 < ((-101573784176 : Int)+1) * 5961323513754962167644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 726948765926135486235 rfl
  have hBridge5 : (rdn q11EdgeS002G020082P08AtanRatio) = N3.frac (-101573784176) 1099511627776 := root129_rdn_cert (-101573784176 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101573784176 : Int) * 68719476736 = (-6348361511 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082P08AtanRatio) = q11EdgeS002G020082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082P08AtanUp_exact : rup q11EdgeS002G020082P08AtanRatio = q11EdgeS002G020082P08AtanUp := by
  have hBridge1 : q11EdgeS002G020082P08AtanRatio = N3.frac (-550711945819990541911) (5961323513754962167644) := rfl
  have hInt2 : 0 < (5961323513754962167644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-101573784175 : Int)-1) * 5961323513754962167644 < (-550711945819990541911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5234374747828826681407 rfl
  have hInt4 : (-550711945819990541911 : Int) * 1099511627776 ≤ (-101573784175 : Int) * 5961323513754962167644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 726948765926135486236 rfl
  have hBridge5 : (rup q11EdgeS002G020082P08AtanRatio) = N3.frac (-101573784175) 1099511627776 := root129_rup_cert (-101573784175 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P08AtanUp = N3.frac (-101573784175) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101573784175 : Int) * 1099511627776 = (-101573784175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082P08AtanRatio) = q11EdgeS002G020082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082P08AtanH0 : Rat := ((8114668240836375840083528095544198302754856582958390198458277125403933736974388074168010470355707345513049312053 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G020082P08AtanH1 : Rat := ((571484874724261936025452001431700004072937939342762368088904062290253047538587395622401147 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G020082P08AtanH2 : Rat := ((72539465416925028442328944052370730241464830345349006184913975746773 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G020082P08AtanH3 : Rat := ((2193221509562526030267443061821455138900739935 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G020082P08AtanH4 : Rat := ((51583316066696981522567 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G020082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P08AtanP1 : Rat := ((40301693874346203121 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G020082P08AtanP2 : Rat := ((1624226529141514272277650618108990140641 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G020082P08AtanP3 : Rat := ((65459080360053160519735549634683967837934699638082143140561 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G020082P08AtanP4 : Rat := ((2638111817967090311551005064710012233918283908730281740525639983032944959890881 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G020082P08AtanP5 : Rat := ((106320374894004609287567082796114293938258970816398662688602745129907590572861887097098436821639601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G020082P08AtanP6 : Rat := ((4284891201583897407066700245011951541576247073610935399821938758024600598669549624167126677644613847129377224203394721 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G020082P08AtanH6_exact : hsum (-q11EdgeS002G020082P08AtanDown ^ 2) 6 0 = q11EdgeS002G020082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge8 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (-40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082P08AtanH5_exact : hsum (-q11EdgeS002G020082P08AtanDown ^ 2) 5 1 = q11EdgeS002G020082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge8 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (-40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-40301693874346203121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH6)) = q11EdgeS002G020082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P08AtanDown ^ 2) 5 0 q11EdgeS002G020082P08AtanH6 q11EdgeS002G020082P08AtanH5 q11EdgeS002G020082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_27167fb4f19d3768 : q11EdgeS002G020082P08AtanH4 = N3.frac (51583316066696981522567) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanH4_exact : hsum (-q11EdgeS002G020082P08AtanDown ^ 2) 4 2 = q11EdgeS002G020082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge8 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (-40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P08AtanH4 = N3.frac (51583316066696981522567) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_27167fb4f19d3768
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-40301693874346203121 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-40301693874346203121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH5) = N3.frac (-40301693874346203121) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-40301693874346203121 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51583316066696981522567 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH5)) = N3.frac (51583316066696981522567) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51583316066696981522567 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51583316066696981522567 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH5)) = q11EdgeS002G020082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P08AtanDown ^ 2) 4 1 q11EdgeS002G020082P08AtanH5 q11EdgeS002G020082P08AtanH4 q11EdgeS002G020082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7108536737fed2cd : q11EdgeS002G020082P08AtanH3 = N3.frac (2193221509562526030267443061821455138900739935) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanH3_exact : hsum (-q11EdgeS002G020082P08AtanDown ^ 2) 3 3 = q11EdgeS002G020082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge8 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (-40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P08AtanH3 = N3.frac (2193221509562526030267443061821455138900739935) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7108536737fed2cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P08AtanH4 = N3.frac (51583316066696981522567) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_27167fb4f19d3768
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-40301693874346203121 : Int) * (51583316066696981522567 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2078895013143665820656149595818950027331607 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH4) = N3.frac (-2078895013143665820656149595818950027331607) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2078895013143665820656149595818950027331607 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2193221509562526030267443061821455138900739935 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH4)) = N3.frac (2193221509562526030267443061821455138900739935) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2193221509562526030267443061821455138900739935 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2193221509562526030267443061821455138900739935 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH4)) = q11EdgeS002G020082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P08AtanDown ^ 2) 3 2 q11EdgeS002G020082P08AtanH4 q11EdgeS002G020082P08AtanH3 q11EdgeS002G020082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e8922405c1e8c2ed : q11EdgeS002G020082P08AtanH2 = N3.frac (72539465416925028442328944052370730241464830345349006184913975746773) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanH2_exact : hsum (-q11EdgeS002G020082P08AtanDown ^ 2) 2 4 = q11EdgeS002G020082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge8 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (-40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P08AtanH2 = N3.frac (72539465416925028442328944052370730241464830345349006184913975746773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e8922405c1e8c2ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P08AtanH3 = N3.frac (2193221509562526030267443061821455138900739935) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7108536737fed2cd
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-40301693874346203121 : Int) * (2193221509562526030267443061821455138900739935 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-88390541877020387865649826482575871105894153446305582864706337135 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH3) = N3.frac (-88390541877020387865649826482575871105894153446305582864706337135) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-88390541877020387865649826482575871105894153446305582864706337135 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72539465416925028442328944052370730241464830345349006184913975746773 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH3)) = N3.frac (72539465416925028442328944052370730241464830345349006184913975746773) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72539465416925028442328944052370730241464830345349006184913975746773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72539465416925028442328944052370730241464830345349006184913975746773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH3)) = q11EdgeS002G020082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P08AtanDown ^ 2) 2 3 q11EdgeS002G020082P08AtanH3 q11EdgeS002G020082P08AtanH2 q11EdgeS002G020082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8e81a881464d116c : q11EdgeS002G020082P08AtanH1 = N3.frac (571484874724261936025452001431700004072937939342762368088904062290253047538587395622401147) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanH1_exact : hsum (-q11EdgeS002G020082P08AtanDown ^ 2) 1 5 = q11EdgeS002G020082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge8 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (-40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P08AtanH1 = N3.frac (571484874724261936025452001431700004072937939342762368088904062290253047538587395622401147) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_8e81a881464d116c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P08AtanH2 = N3.frac (72539465416925028442328944052370730241464830345349006184913975746773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e8922405c1e8c2ed
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-40301693874346203121 : Int) * (72539465416925028442328944052370730241464830345349006184913975746773 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-2923463329041635664014495177878066243088914828174245554831831021346171510888653118278533 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH2) = N3.frac (-2923463329041635664014495177878066243088914828174245554831831021346171510888653118278533) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-2923463329041635664014495177878066243088914828174245554831831021346171510888653118278533 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (571484874724261936025452001431700004072937939342762368088904062290253047538587395622401147 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH2)) = N3.frac (571484874724261936025452001431700004072937939342762368088904062290253047538587395622401147) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (571484874724261936025452001431700004072937939342762368088904062290253047538587395622401147 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (571484874724261936025452001431700004072937939342762368088904062290253047538587395622401147 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH2)) = q11EdgeS002G020082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P08AtanDown ^ 2) 1 4 q11EdgeS002G020082P08AtanH2 q11EdgeS002G020082P08AtanH1 q11EdgeS002G020082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1197ce75a7982001 : q11EdgeS002G020082P08AtanH0 = N3.frac (8114668240836375840083528095544198302754856582958390198458277125403933736974388074168010470355707345513049312053) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanH0_exact : hsum (-q11EdgeS002G020082P08AtanDown ^ 2) 0 6 = q11EdgeS002G020082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge8 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (-40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P08AtanH0 = N3.frac (8114668240836375840083528095544198302754856582958390198458277125403933736974388074168010470355707345513049312053) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1197ce75a7982001
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P08AtanH1 = N3.frac (571484874724261936025452001431700004072937939342762368088904062290253047538587395622401147) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_8e81a881464d116c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-40301693874346203121 : Int) * (571484874724261936025452001431700004072937939342762368088904062290253047538587395622401147 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-23031808474956294553522172330854497101883449008938153542486090955170535047730182433706559047516210492605379787 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH1) = N3.frac (-23031808474956294553522172330854497101883449008938153542486090955170535047730182433706559047516210492605379787) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-23031808474956294553522172330854497101883449008938153542486090955170535047730182433706559047516210492605379787 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8114668240836375840083528095544198302754856582958390198458277125403933736974388074168010470355707345513049312053 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH1)) = N3.frac (8114668240836375840083528095544198302754856582958390198458277125403933736974388074168010470355707345513049312053) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8114668240836375840083528095544198302754856582958390198458277125403933736974388074168010470355707345513049312053 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8114668240836375840083528095544198302754856582958390198458277125403933736974388074168010470355707345513049312053 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P08AtanDown ^ 2)) * q11EdgeS002G020082P08AtanH1)) = q11EdgeS002G020082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P08AtanDown ^ 2) 0 5 q11EdgeS002G020082P08AtanH1 q11EdgeS002G020082P08AtanH0 q11EdgeS002G020082P08AtanH1_exact hBridge33
theorem q11EdgeS002G020082P08AtanP0_exact : (q11EdgeS002G020082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G020082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eeb715b873035131 : q11EdgeS002G020082P08AtanP1 = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanP1_exact : (q11EdgeS002G020082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G020082P08AtanP1 = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_eeb715b873035131
  have hBridge2 : q11EdgeS002G020082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge10 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (40301693874346203121 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P08AtanP0 * (q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40301693874346203121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (40301693874346203121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P08AtanP0 * (q11EdgeS002G020082P08AtanDown ^ 2)) = q11EdgeS002G020082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08AtanDown ^ 2) 0 q11EdgeS002G020082P08AtanP0 q11EdgeS002G020082P08AtanP1 q11EdgeS002G020082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_af11a39f054b4361 : q11EdgeS002G020082P08AtanP2 = N3.frac (1624226529141514272277650618108990140641) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanP2_exact : (q11EdgeS002G020082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G020082P08AtanP2 = N3.frac (1624226529141514272277650618108990140641) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_af11a39f054b4361
  have hBridge2 : q11EdgeS002G020082P08AtanP1 = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_eeb715b873035131
  have hBridge3 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge10 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40301693874346203121 : Int) * (40301693874346203121 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1624226529141514272277650618108990140641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P08AtanP1 * (q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (1624226529141514272277650618108990140641) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1624226529141514272277650618108990140641 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1624226529141514272277650618108990140641 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P08AtanP1 * (q11EdgeS002G020082P08AtanDown ^ 2)) = q11EdgeS002G020082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08AtanDown ^ 2) 1 q11EdgeS002G020082P08AtanP1 q11EdgeS002G020082P08AtanP2 q11EdgeS002G020082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_30ead393f7ca9f44 : q11EdgeS002G020082P08AtanP3 = N3.frac (65459080360053160519735549634683967837934699638082143140561) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanP3_exact : (q11EdgeS002G020082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G020082P08AtanP3 = N3.frac (65459080360053160519735549634683967837934699638082143140561) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_30ead393f7ca9f44
  have hBridge2 : q11EdgeS002G020082P08AtanP2 = N3.frac (1624226529141514272277650618108990140641) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_af11a39f054b4361
  have hBridge3 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge10 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1624226529141514272277650618108990140641 : Int) * (40301693874346203121 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (65459080360053160519735549634683967837934699638082143140561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P08AtanP2 * (q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (65459080360053160519735549634683967837934699638082143140561) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65459080360053160519735549634683967837934699638082143140561 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (65459080360053160519735549634683967837934699638082143140561 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P08AtanP2 * (q11EdgeS002G020082P08AtanDown ^ 2)) = q11EdgeS002G020082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08AtanDown ^ 2) 2 q11EdgeS002G020082P08AtanP2 q11EdgeS002G020082P08AtanP3 q11EdgeS002G020082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b806f59d0af24bb0 : q11EdgeS002G020082P08AtanP4 = N3.frac (2638111817967090311551005064710012233918283908730281740525639983032944959890881) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanP4_exact : (q11EdgeS002G020082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G020082P08AtanP4 = N3.frac (2638111817967090311551005064710012233918283908730281740525639983032944959890881) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b806f59d0af24bb0
  have hBridge2 : q11EdgeS002G020082P08AtanP3 = N3.frac (65459080360053160519735549634683967837934699638082143140561) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_30ead393f7ca9f44
  have hBridge3 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge10 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65459080360053160519735549634683967837934699638082143140561 : Int) * (40301693874346203121 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (2638111817967090311551005064710012233918283908730281740525639983032944959890881 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P08AtanP3 * (q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (2638111817967090311551005064710012233918283908730281740525639983032944959890881) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2638111817967090311551005064710012233918283908730281740525639983032944959890881 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (2638111817967090311551005064710012233918283908730281740525639983032944959890881 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P08AtanP3 * (q11EdgeS002G020082P08AtanDown ^ 2)) = q11EdgeS002G020082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08AtanDown ^ 2) 3 q11EdgeS002G020082P08AtanP3 q11EdgeS002G020082P08AtanP4 q11EdgeS002G020082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5af49a3deb79c93e : q11EdgeS002G020082P08AtanP5 = N3.frac (106320374894004609287567082796114293938258970816398662688602745129907590572861887097098436821639601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanP5_exact : (q11EdgeS002G020082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G020082P08AtanP5 = N3.frac (106320374894004609287567082796114293938258970816398662688602745129907590572861887097098436821639601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_5af49a3deb79c93e
  have hBridge2 : q11EdgeS002G020082P08AtanP4 = N3.frac (2638111817967090311551005064710012233918283908730281740525639983032944959890881) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b806f59d0af24bb0
  have hBridge3 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge10 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2638111817967090311551005064710012233918283908730281740525639983032944959890881 : Int) * (40301693874346203121 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (106320374894004609287567082796114293938258970816398662688602745129907590572861887097098436821639601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P08AtanP4 * (q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (106320374894004609287567082796114293938258970816398662688602745129907590572861887097098436821639601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106320374894004609287567082796114293938258970816398662688602745129907590572861887097098436821639601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (106320374894004609287567082796114293938258970816398662688602745129907590572861887097098436821639601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P08AtanP4 * (q11EdgeS002G020082P08AtanDown ^ 2)) = q11EdgeS002G020082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08AtanDown ^ 2) 4 q11EdgeS002G020082P08AtanP4 q11EdgeS002G020082P08AtanP5 q11EdgeS002G020082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9d59c6e78af31253 : q11EdgeS002G020082P08AtanP6 = N3.frac (4284891201583897407066700245011951541576247073610935399821938758024600598669549624167126677644613847129377224203394721) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanP6_exact : (q11EdgeS002G020082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G020082P08AtanP6 = N3.frac (4284891201583897407066700245011951541576247073610935399821938758024600598669549624167126677644613847129377224203394721) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_9d59c6e78af31253
  have hBridge2 : q11EdgeS002G020082P08AtanP5 = N3.frac (106320374894004609287567082796114293938258970816398662688602745129907590572861887097098436821639601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_5af49a3deb79c93e
  have hBridge3 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6348361511 : Int) * (-6348361511 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (40301693874346203121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P08AtanDown ^ 2) = (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanDown) := pow_two q11EdgeS002G020082P08AtanDown
  have hBridge10 : (q11EdgeS002G020082P08AtanDown ^ 2) = N3.frac (40301693874346203121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106320374894004609287567082796114293938258970816398662688602745129907590572861887097098436821639601 : Int) * (40301693874346203121 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (4284891201583897407066700245011951541576247073610935399821938758024600598669549624167126677644613847129377224203394721 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P08AtanP5 * (q11EdgeS002G020082P08AtanDown ^ 2)) = N3.frac (4284891201583897407066700245011951541576247073610935399821938758024600598669549624167126677644613847129377224203394721) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4284891201583897407066700245011951541576247073610935399821938758024600598669549624167126677644613847129377224203394721 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (4284891201583897407066700245011951541576247073610935399821938758024600598669549624167126677644613847129377224203394721 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P08AtanP5 * (q11EdgeS002G020082P08AtanDown ^ 2)) = q11EdgeS002G020082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P08AtanDown ^ 2) 5 q11EdgeS002G020082P08AtanP5 q11EdgeS002G020082P08AtanP6 q11EdgeS002G020082P08AtanP5_exact hBridge19
def q11EdgeS002G020082P08AtanSeries : QI := ⟨((-3162535861781716137231489756668779370814331534748299852844547675476109227334263679496431205557102707355415585638487501294588252817747513501582399 : Rat) / (45045 * 2 ^ 468)), ((-3162535861750303900512577833078554737154180940962668605270537770409629770800671916652261136616016349554822828645801088251030944203119882971610049 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G020082P08AtanShifted : QI := ⟨((500468252736426869633769176834221864849905158633488024490827832707782248882939371824205625575087114039663474270865732809636446427173026060495694810659190736369 : Rat) / (4295825958251953125 * 2 ^ 468)), ((500468252739422573978287230317521958401936361959745248279198112718058422705113530495665980795751462638881918924350552720782040964203985034005365365527766891023 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS002G020082P08AtanPositive : QI := ⟨((4642389659784134139784323834851927685423698584672935097819462932660087406756800166251401622314227610286563551496296866300167493656171445738805016248577422525937 : Rat) / (4295825958251953125 * 2 ^ 468)), ((4642389659787129844145212113503175585168126933462349903732813100216443701591664187933907925901425963613896134089482426116655362086079534704822719868626472270351 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS002G020082P08AtanValue : QI := ⟨((1559038241451 : Rat) / 1099511627776), ((1559038241453 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_eef13a18cd2cd9d4 : q11EdgeS002G020082P08AtanSeries.lo = N3.frac (-3162535861781716137231489756668779370814331534748299852844547675476109227334263679496431205557102707355415585638487501294588252817747513501582399) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a95c1777013f5a74 : q11EdgeS002G020082P08AtanSeries.hi = N3.frac (-3162535861750303900512577833078554737154180940962668605270537770409629770800671916652261136616016349554822828645801088251030944203119882971610049) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanSeries_exact : atser q11EdgeS002G020082P08AtanRatio = q11EdgeS002G020082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082P08AtanRatio q11EdgeS002G020082P08AtanDown q11EdgeS002G020082P08AtanUp q11EdgeS002G020082P08AtanH0 q11EdgeS002G020082P08AtanP6 q11EdgeS002G020082P08AtanSeries
    q11EdgeS002G020082P08AtanDown_exact q11EdgeS002G020082P08AtanUp_exact q11EdgeS002G020082P08AtanH0_exact q11EdgeS002G020082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P08AtanDown = N3.frac (-6348361511) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G020082P08AtanUp = N3.frac (-101573784175) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082P08AtanH0 = N3.frac (8114668240836375840083528095544198302754856582958390198458277125403933736974388074168010470355707345513049312053) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1197ce75a7982001
  have hBridge7 : q11EdgeS002G020082P08AtanP6 = N3.frac (4284891201583897407066700245011951541576247073610935399821938758024600598669549624167126677644613847129377224203394721) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_9d59c6e78af31253
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6348361511 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6348361510 rfl
  have hBridge11 : q11EdgeS002G020082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-6348361511 : Int) * (8114668240836375840083528095544198302754856582958390198458277125403933736974388074168010470355707345513049312053 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-51514847534659726831916560786839919104560456799578022850412178042286053263802602842825611017451178991435020800882293592083 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanH0) = N3.frac (-51514847534659726831916560786839919104560456799578022850412178042286053263802602842825611017451178991435020800882293592083) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G020082P08AtanDown) = N3.frac (6348361511) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6348361511) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6348361511 : Int) * (4284891201583897407066700245011951541576247073610935399821938758024600598669549624167126677644613847129377224203394721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (27202038382957756536394939245208142901539763193938046080936992264842516831741326641767102431820370683573776207532848682336983431 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G020082P08AtanDown) * q11EdgeS002G020082P08AtanP6) = N3.frac (27202038382957756536394939245208142901539763193938046080936992264842516831741326641767102431820370683573776207532848682336983431) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27202038382957756536394939245208142901539763193938046080936992264842516831741326641767102431820370683573776207532848682336983431 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (27202038382957756536394939245208142901539763193938046080936992264842516831741326641767102431820370683573776207532848682336983431 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G020082P08AtanDown) * q11EdgeS002G020082P08AtanP6) / (13 : Rat)) = N3.frac (27202038382957756536394939245208142901539763193938046080936992264842516831741326641767102431820370683573776207532848682336983431) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-51514847534659726831916560786839919104560456799578022850412178042286053263802602842825611017451178991435020800882293592083 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (27202038382957756536394939245208142901539763193938046080936992264842516831741326641767102431820370683573776207532848682336983431 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3162535861781716137231489756668779370814331534748299852844547675476109227334263679496431205557102707355415585638487501294588252817747513501582399 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanH0) - (((-q11EdgeS002G020082P08AtanDown) * q11EdgeS002G020082P08AtanP6) / (13 : Rat))) = N3.frac (-3162535861781716137231489756668779370814331534748299852844547675476109227334263679496431205557102707355415585638487501294588252817747513501582399) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-51514847534659726831916560786839919104560456799578022850412178042286053263802602842825611017451178991435020800882293592083 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (27202038382957756536394939245208142901539763193938046080936992264842516831741326641767102431820370683573776207532848682336983431 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3162535861781527627105495859415982153885362242317992182285613684816768333977868320854787238163475261335563070469650335025470050176378918206405569 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanH0) + (((-q11EdgeS002G020082P08AtanDown) * q11EdgeS002G020082P08AtanP6) / (13 : Rat))) = N3.frac (-3162535861781527627105495859415982153885362242317992182285613684816768333977868320854787238163475261335563070469650335025470050176378918206405569) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-101573784175 : Int) * 68719476736 - (-6348361511 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS002G020082P08AtanUp - q11EdgeS002G020082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3162535861781527627105495859415982153885362242317992182285613684816768333977868320854787238163475261335563070469650335025470050176378918206405569 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3162535861750303900512577833078554737154180940962668605270537770409629770800671916652261136616016349554822828645801088251030944203119882971610049 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanH0) + (((-q11EdgeS002G020082P08AtanDown) * q11EdgeS002G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P08AtanUp - q11EdgeS002G020082P08AtanDown)) = N3.frac (-3162535861750303900512577833078554737154180940962668605270537770409629770800671916652261136616016349554822828645801088251030944203119882971610049) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G020082P08AtanSeries.lo = N3.frac (-3162535861781716137231489756668779370814331534748299852844547675476109227334263679496431205557102707355415585638487501294588252817747513501582399) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eef13a18cd2cd9d4
  have hBridge53 : q11EdgeS002G020082P08AtanSeries.hi = N3.frac (-3162535861750303900512577833078554737154180940962668605270537770409629770800671916652261136616016349554822828645801088251030944203119882971610049) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a95c1777013f5a74
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3162535861781716137231489756668779370814331534748299852844547675476109227334263679496431205557102707355415585638487501294588252817747513501582399 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3162535861781716137231489756668779370814331534748299852844547675476109227334263679496431205557102707355415585638487501294588252817747513501582399 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanH0) - (((-q11EdgeS002G020082P08AtanDown) * q11EdgeS002G020082P08AtanP6) / (13 : Rat))) = q11EdgeS002G020082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3162535861750303900512577833078554737154180940962668605270537770409629770800671916652261136616016349554822828645801088251030944203119882971610049 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3162535861750303900512577833078554737154180940962668605270537770409629770800671916652261136616016349554822828645801088251030944203119882971610049 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G020082P08AtanDown * q11EdgeS002G020082P08AtanH0) + (((-q11EdgeS002G020082P08AtanDown) * q11EdgeS002G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P08AtanUp - q11EdgeS002G020082P08AtanDown)) = q11EdgeS002G020082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e4df00e32a43f1a7 : q11EdgeS002G020082P08AtanShifted.lo = N3.frac (500468252736426869633769176834221864849905158633488024490827832707782248882939371824205625575087114039663474270865732809636446427173026060495694810659190736369) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fef5e6e456905c10 : q11EdgeS002G020082P08AtanShifted.hi = N3.frac (500468252739422573978287230317521958401936361959745248279198112718058422705113530495665980795751462638881918924350552720782040964203985034005365365527766891023) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanShifted_exact : atanS q11EdgeS002G020082P08AtanReduced = q11EdgeS002G020082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082P08AtanReduced q11EdgeS002G020082P08AtanRatio q11EdgeS002G020082P08AtanIndex q11EdgeS002G020082P08AtanSeries q11EdgeS002G020082P08AtanShifted
    q11EdgeS002G020082P08AtanIndex_exact q11EdgeS002G020082P08AtanRatio_exact q11EdgeS002G020082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G020082P08AtanSeries.lo = N3.frac (-3162535861781716137231489756668779370814331534748299852844547675476109227334263679496431205557102707355415585638487501294588252817747513501582399) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eef13a18cd2cd9d4
  have hBridge9 : q11EdgeS002G020082P08AtanSeries.hi = N3.frac (-3162535861750303900512577833078554737154180940962668605270537770409629770800671916652261136616016349554822828645801088251030944203119882971610049) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a95c1777013f5a74
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3162535861781716137231489756668779370814331534748299852844547675476109227334263679496431205557102707355415585638487501294588252817747513501582399 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (500468252736426869633769176834221864849905158633488024490827832707782248882939371824205625575087114039663474270865732809636446427173026060495694810659190736369 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G020082P08AtanSeries.lo) = N3.frac (500468252736426869633769176834221864849905158633488024490827832707782248882939371824205625575087114039663474270865732809636446427173026060495694810659190736369) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3162535861750303900512577833078554737154180940962668605270537770409629770800671916652261136616016349554822828645801088251030944203119882971610049 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (500468252739422573978287230317521958401936361959745248279198112718058422705113530495665980795751462638881918924350552720782040964203985034005365365527766891023 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G020082P08AtanSeries.hi) = N3.frac (500468252739422573978287230317521958401936361959745248279198112718058422705113530495665980795751462638881918924350552720782040964203985034005365365527766891023) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G020082P08AtanShifted.lo = N3.frac (500468252736426869633769176834221864849905158633488024490827832707782248882939371824205625575087114039663474270865732809636446427173026060495694810659190736369) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4df00e32a43f1a7
  have hBridge21 : q11EdgeS002G020082P08AtanShifted.hi = N3.frac (500468252739422573978287230317521958401936361959745248279198112718058422705113530495665980795751462638881918924350552720782040964203985034005365365527766891023) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fef5e6e456905c10
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (500468252736426869633769176834221864849905158633488024490827832707782248882939371824205625575087114039663474270865732809636446427173026060495694810659190736369 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (500468252736426869633769176834221864849905158633488024490827832707782248882939371824205625575087114039663474270865732809636446427173026060495694810659190736369 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G020082P08AtanSeries.lo) = q11EdgeS002G020082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (500468252739422573978287230317521958401936361959745248279198112718058422705113530495665980795751462638881918924350552720782040964203985034005365365527766891023 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (500468252739422573978287230317521958401936361959745248279198112718058422705113530495665980795751462638881918924350552720782040964203985034005365365527766891023 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G020082P08AtanSeries.hi) = q11EdgeS002G020082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G020082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d4e3f63a4bc6ccd3 : q11EdgeS002G020082P08AtanPositive.lo = N3.frac (4642389659784134139784323834851927685423698584672935097819462932660087406756800166251401622314227610286563551496296866300167493656171445738805016248577422525937) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9092f3088ba3472e : q11EdgeS002G020082P08AtanPositive.hi = N3.frac (4642389659787129844145212113503175585168126933462349903732813100216443701591664187933907925901425963613896134089482426116655362086079534704822719868626472270351) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P08AtanPositive_exact : atanP q11EdgeS002G020082P08AtanMagnitude = q11EdgeS002G020082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082P08AtanMagnitude q11EdgeS002G020082P08AtanReduced q11EdgeS002G020082P08AtanShifted q11EdgeS002G020082P08AtanPositive
    q11EdgeS002G020082P08AtanReduced_exact q11EdgeS002G020082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P08AtanMagnitude = N3.frac (1435059176519990541911) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (1435059176519990541911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1213972368844990541910 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082P08AtanShifted.lo = N3.frac (500468252736426869633769176834221864849905158633488024490827832707782248882939371824205625575087114039663474270865732809636446427173026060495694810659190736369) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4df00e32a43f1a7
  have hBridge24 : q11EdgeS002G020082P08AtanShifted.hi = N3.frac (500468252739422573978287230317521958401936361959745248279198112718058422705113530495665980795751462638881918924350552720782040964203985034005365365527766891023) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fef5e6e456905c10
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (500468252739422573978287230317521958401936361959745248279198112718058422705113530495665980795751462638881918924350552720782040964203985034005365365527766891023 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4642389659784134139784323834851927685423698584672935097819462932660087406756800166251401622314227610286563551496296866300167493656171445738805016248577422525937 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P08AtanShifted.hi) = N3.frac (4642389659784134139784323834851927685423698584672935097819462932660087406756800166251401622314227610286563551496296866300167493656171445738805016248577422525937) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (500468252736426869633769176834221864849905158633488024490827832707782248882939371824205625575087114039663474270865732809636446427173026060495694810659190736369 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4642389659787129844145212113503175585168126933462349903732813100216443701591664187933907925901425963613896134089482426116655362086079534704822719868626472270351 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P08AtanShifted.lo) = N3.frac (4642389659787129844145212113503175585168126933462349903732813100216443701591664187933907925901425963613896134089482426116655362086079534704822719868626472270351) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082P08AtanPositive.lo = N3.frac (4642389659784134139784323834851927685423698584672935097819462932660087406756800166251401622314227610286563551496296866300167493656171445738805016248577422525937) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d4e3f63a4bc6ccd3
  have hBridge46 : q11EdgeS002G020082P08AtanPositive.hi = N3.frac (4642389659787129844145212113503175585168126933462349903732813100216443701591664187933907925901425963613896134089482426116655362086079534704822719868626472270351) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9092f3088ba3472e
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (4642389659784134139784323834851927685423698584672935097819462932660087406756800166251401622314227610286563551496296866300167493656171445738805016248577422525937 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4642389659784134139784323834851927685423698584672935097819462932660087406756800166251401622314227610286563551496296866300167493656171445738805016248577422525937 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P08AtanShifted.hi) = q11EdgeS002G020082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (4642389659787129844145212113503175585168126933462349903732813100216443701591664187933907925901425963613896134089482426116655362086079534704822719868626472270351 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4642389659787129844145212113503175585168126933462349903732813100216443701591664187933907925901425963613896134089482426116655362086079534704822719868626472270351 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P08AtanShifted.lo) = q11EdgeS002G020082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082P08AtanValue_exact : atanI q11EdgeS002G020082P08AtanArgument = q11EdgeS002G020082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082P08AtanArgument q11EdgeS002G020082P08AtanMagnitude q11EdgeS002G020082P08AtanPositive q11EdgeS002G020082P08AtanValue
    q11EdgeS002G020082P08AtanMagnitude_exact q11EdgeS002G020082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P08AtanArgument = N3.frac (1435059176519990541911) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (1435059176519990541911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1435059176519990541911 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P08AtanPositive.lo = N3.frac (4642389659784134139784323834851927685423698584672935097819462932660087406756800166251401622314227610286563551496296866300167493656171445738805016248577422525937) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d4e3f63a4bc6ccd3
  have hBridge10 : q11EdgeS002G020082P08AtanPositive.hi = N3.frac (4642389659787129844145212113503175585168126933462349903732813100216443701591664187933907925901425963613896134089482426116655362086079534704822719868626472270351) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9092f3088ba3472e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1559038241451 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (4642389659784134139784323834851927685423698584672935097819462932660087406756800166251401622314227610286563551496296866300167493656171445738805016248577422525937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 874393463352655410869660166499783363228715580424020464153952405663829489909019167867200104670274286815228234694464585353858907848842116195490885855520449626112 rfl
  have hInt13 : (4642389659784134139784323834851927685423698584672935097819462932660087406756800166251401622314227610286563551496296866300167493656171445738805016248577422525937 : Int) * 1099511627776 < ((1559038241451 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2399651570236905827609768926131733061767261928792003738384020196545360183397781777755627483269873694253226543880961413147747705187252601756509114144479550373887 rfl
  have hBridge14 : (rdn q11EdgeS002G020082P08AtanPositive.lo) = N3.frac (1559038241451) 1099511627776 := root129_rdn_cert (1559038241451 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1559038241453 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (4642389659787129844145212113503175585168126933462349903732813100216443701591664187933907925901425963613896134089482426116655362086079534704822719868626472270351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 894160207939027181502479135565935102282090359470749400987633752760161412352482342785661939052359944902191535163430647577016555908297453957149399298154352869375 rfl
  have hInt17 : (4642389659787129844145212113503175585168126933462349903732813100216443701591664187933907925901425963613896134089482426116655362086079534704822719868626472270351 : Int) * 1099511627776 ≤ (1559038241453 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2379884825650534056976949957065581322713887149745274801550338849449028260954318602837165648887788036166263243411995350924590057127797263994850600701845647130624 rfl
  have hBridge18 : (rup q11EdgeS002G020082P08AtanPositive.hi) = N3.frac (1559038241453) 1099511627776 := root129_rup_cert (1559038241453 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082P08AtanValue.lo = N3.frac (1559038241451) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G020082P08AtanValue.hi = N3.frac (1559038241453) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1559038241451 : Int) * 1099511627776 = (1559038241451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082P08AtanPositive.lo) = q11EdgeS002G020082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1559038241453 : Int) * 1099511627776 = (1559038241453 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082P08AtanPositive.hi) = q11EdgeS002G020082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082P08 : EV := ⟨⟨((-800199063555 : Rat) / 1099511627776), ((-800199061411 : Rat) / 1099511627776)⟩, ⟨((316315620359 : Rat) / 2199023255552), ((158157812057 : Rat) / 1099511627776)⟩, ⟨((1559038241451 : Rat) / 1099511627776), ((1559038241453 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G020082P08AtU_exact : edge q11EdgeS002G020082P08U q11EdgeS002G020082Y = q11EdgeS002G020082P08 := by
  refine q11Edge082_exact q11EdgeS002G020082P08U q11EdgeS002G020082Y q11EdgeS002G020082P08LogArgument q11EdgeS002G020082P08AtanArgument q11EdgeS002G020082P08LogValue q11EdgeS002G020082P08AtanValue q11EdgeS002G020082P08
    q11EdgeS002G020082P08LogArgument_exact q11EdgeS002G020082P08AtanArgument_exact q11EdgeS002G020082P08LogValue_exact q11EdgeS002G020082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P08U = N3.frac (1435059176519990541911) (1257456665819175445000) := rfl
  have hBridge5 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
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
  have hInt17 : 0 < (1257456665819175445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257456665819175444999 rfl
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (1435059176519990541911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1435059176519990541911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082P08LogValue.lo = N3.frac (316315620359) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G020082P08LogValue.hi = N3.frac (158157812057) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316315620359 : Int) * (2199023255552 : Int) = (316315620359 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.lo) = N3.frac (316315620359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158157812057 : Int) * (1099511627776 : Int) = (158157812057 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.hi) = N3.frac (158157812057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082P08AtanValue.lo = N3.frac (1559038241451) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G020082P08AtanValue.hi = N3.frac (1559038241453) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316315620359 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882707635193 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1882707635193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1435059176519990541911 : Int) * (-1882707635193 : Int) * (2765176450985246508012158320640000 : Int) = (-2701796868587965344451985365073823 : Int) * 1257456665819175445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2701796868587965344451985365073823) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (1559038241451 : Int) * (4320588204664447668768997376 : Int) = (1077133712017648281051328125 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082P08AtanValue.lo) = N3.frac (1077133712017648281051328125) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2701796868587965344451985365073823 : Int) * 4320588204664447668768997376 + (1077133712017648281051328125 : Int) * 2765176450985246508012158320640000) * (2765176450985246508012158320640000 : Int) = (-2012431292896670444579135365073823 : Int) * 2765176450985246508012158320640000 * 4320588204664447668768997376 := rfl
  have hBridge57 : ((q11EdgeS002G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P08AtanValue.lo)) = N3.frac (-2012431292896670444579135365073823) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158157812057 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941353815719 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.hi) - (1 : Rat)) = N3.frac (-941353815719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1435059176519990541911 : Int) * (-941353815719 : Int) * (1382588225492623254006079160320000 : Int) = (-1350898431599659068309710440099009 : Int) * 1257456665819175445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1350898431599659068309710440099009) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (1559038241453 : Int) * (4320588204664447668768997376 : Int) = (1077133712019030073599296875 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082P08AtanValue.hi) = N3.frac (1077133712019030073599296875) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1350898431599659068309710440099009 : Int) * 4320588204664447668768997376 + (1077133712019030073599296875 : Int) * 1382588225492623254006079160320000) * (1382588225492623254006079160320000 : Int) = (-1006215643753569444757935440099009 : Int) * 1382588225492623254006079160320000 * 4320588204664447668768997376 := rfl
  have hBridge77 : ((q11EdgeS002G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P08AtanValue.hi)) = N3.frac (-1006215643753569444757935440099009) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2765176450985246508012158320640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-800199063555 : Int) * 2765176450985246508012158320640000 ≤ (-2012431292896670444579135365073823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2554266142328172231562283137892352 rfl
  have hInt80 : (-2012431292896670444579135365073823 : Int) * 1099511627776 < ((-800199063555 : Int)+1) * 2765176450985246508012158320640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210910308657074276449875182747647 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P08AtanValue.lo))) = N3.frac (-800199063555) 1099511627776 := root129_rdn_cert (-800199063555 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1382588225492623254006079160320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-800199061411 : Int)-1) * 1382588225492623254006079160320000 < (-1006215643753569444757935440099009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1316872369335706993856745377366015 rfl
  have hInt84 : (-1006215643753569444757935440099009 : Int) * 1099511627776 ≤ (-800199061411 : Int) * 1382588225492623254006079160320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65715856156916260149333782953984 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P08AtanValue.hi))) = N3.frac (-800199061411) 1099511627776 := root129_rup_cert (-800199061411 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082P08.g.lo = N3.frac (-800199063555) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-800199063555 : Int) * 1099511627776 = (-800199063555 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P08AtanValue.lo))) = q11EdgeS002G020082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082P08.g.hi = N3.frac (-800199061411) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-800199061411 : Int) * 1099511627776 = (-800199061411 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P08AtanValue.hi))) = q11EdgeS002G020082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082P08.l.lo = N3.frac (316315620359) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316315620359 : Int) * 2199023255552 = (316315620359 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.lo) = q11EdgeS002G020082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082P08.l.hi = N3.frac (158157812057) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158157812057 : Int) * 1099511627776 = (158157812057 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P08LogValue.hi) = q11EdgeS002G020082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082P08.a.lo = N3.frac (1559038241451) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1559038241451 : Int) * 1099511627776 = (1559038241451 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G020082P08AtanValue.lo = q11EdgeS002G020082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082P08.a.hi = N3.frac (1559038241453) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1559038241453 : Int) * 1099511627776 = (1559038241453 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G020082P08AtanValue.hi = q11EdgeS002G020082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082P08_exact : edge (q11EdgeS002G020082X - pinnedEdge 8) q11EdgeS002G020082Y = q11EdgeS002G020082P08 := by
  rw [q11EdgeS002G020082P08U_exact]
  exact q11EdgeS002G020082P08AtU_exact

end Li2Lean.P0.Q11Data
end
