/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G006.Coordinates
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
def q11EdgeS003G006082P06U : Rat := ((6977520159959381401929 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082P06LogArgument : Rat := ((49927735631487652590081470647789253444921041 : Rat) / 25475898858682115980209165386272176025000000)
def q11EdgeS003G006082P06AtanArgument : Rat := ((6977520159959381401929 : Rat) / 1114427229050000000000)
theorem q11EdgeS003G006082P06U_exact : q11EdgeS003G006082X - pinnedEdge 6 = q11EdgeS003G006082P06U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 32 - (32 : Int) * 5047365536463761605000) * (5047365536463761605000 : Int) = (6977520159959381401929 : Int) * 5047365536463761605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G006082X - pinnedEdge 6) = N3.frac (6977520159959381401929) (5047365536463761605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082P06U = N3.frac (6977520159959381401929) (5047365536463761605000) := rfl
  have hInt9 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6977520159959381401929 : Int) * 5047365536463761605000 = (6977520159959381401929 : Int) * 5047365536463761605000 := rfl
  have hBridge12 : (q11EdgeS003G006082X - pinnedEdge 6) = q11EdgeS003G006082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082P06LogArgument_exact : q11EdgeS003G006082P06U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082P06LogArgument := by
  have hBridge1 : q11EdgeS003G006082P06U = N3.frac (6977520159959381401929) (5047365536463761605000) := rfl
  have hInt2 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6977520159959381401929 : Int) * (6977520159959381401929 : Int) * (25475898858682115980209165386272176025000000 : Int) = (48685787582639591426178970647789253444921041 : Int) * 5047365536463761605000 * 5047365536463761605000 := rfl
  have hBridge6 : (q11EdgeS003G006082P06U * q11EdgeS003G006082P06U) = N3.frac (48685787582639591426178970647789253444921041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06U ^ 2) = (q11EdgeS003G006082P06U * q11EdgeS003G006082P06U) := pow_two q11EdgeS003G006082P06U
  have hBridge8 : (q11EdgeS003G006082P06U ^ 2) = N3.frac (48685787582639591426178970647789253444921041) (25475898858682115980209165386272176025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48685787582639591426178970647789253444921041 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 25475898858682115980209165386272176025000000) * (25475898858682115980209165386272176025000000 : Int) = (49927735631487652590081470647789253444921041 : Int) * 25475898858682115980209165386272176025000000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082P06U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (49927735631487652590081470647789253444921041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082P06LogArgument = N3.frac (49927735631487652590081470647789253444921041) (25475898858682115980209165386272176025000000) := rfl
  have hInt23 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49927735631487652590081470647789253444921041 : Int) * 25475898858682115980209165386272176025000000 = (49927735631487652590081470647789253444921041 : Int) * 25475898858682115980209165386272176025000000 := rfl
  have hBridge26 : ((q11EdgeS003G006082P06U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082P06AtanArgument_exact : q11EdgeS003G006082P06U / q11EdgeS003G006082Y = q11EdgeS003G006082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G006082P06U = N3.frac (6977520159959381401929) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6977520159959381401929 : Int) * 1009473107292752321 * (1114427229050000000000 : Int) = (6977520159959381401929 : Int) * 5047365536463761605000 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082P06U / q11EdgeS003G006082Y) = N3.frac (6977520159959381401929) (1114427229050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082P06AtanArgument = N3.frac (6977520159959381401929) (1114427229050000000000) := rfl
  have hInt10 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6977520159959381401929 : Int) * 1114427229050000000000 = (6977520159959381401929 : Int) * 1114427229050000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082P06U / q11EdgeS003G006082Y) = q11EdgeS003G006082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082P06LogK : Int := 1
def q11EdgeS003G006082P06LogDown : Rat := ((16834577095 : Rat) / 17179869184)
def q11EdgeS003G006082P06LogUp : Rat := ((1077412934081 : Rat) / 1099511627776)
def q11EdgeS003G006082P06LogY : Rat := ((-345292089 : Rat) / 34014446279)
theorem q11EdgeS003G006082P06LogK_exact : logRed q11EdgeS003G006082P06LogArgument = q11EdgeS003G006082P06LogK := by
  have hBridge1 : q11EdgeS003G006082P06LogArgument = N3.frac (49927735631487652590081470647789253444921041) (25475898858682115980209165386272176025000000) := rfl
  have hInt2 : (25475898858682115980209165386272176025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2660496567632013340513068524182478656056561 : Int) * 49927735631487652590081470647789253444921041 + (-5214048384084493215141907598267448680525243 : Int) * 25475898858682115980209165386272176025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082P06LogArgument.num = (49927735631487652590081470647789253444921041 : Int) ∧ q11EdgeS003G006082P06LogArgument.den = (25475898858682115980209165386272176025000000 : Nat) := N3.canonical hInt2 (2660496567632013340513068524182478656056561) (-5214048384084493215141907598267448680525243) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49927735631487652590081470647789253444921041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49927735631487652590081470647789253444921041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49927735631487652590081470647789253444921041 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25475898858682115980209165386272176025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25475898858682115980209165386272176025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25475898858682115980209165386272176025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50951797717364231960418330772544352050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49927735631487652590081470647789253444921041 : Int) * 1 * (50951797717364231960418330772544352050000000 : Int) = (49927735631487652590081470647789253444921041 : Int) * 25475898858682115980209165386272176025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082P06LogArgument / pow2z (1 : Int)) = N3.frac (49927735631487652590081470647789253444921041) (50951797717364231960418330772544352050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50951797717364231960418330772544352050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50951797717364231960418330772544352049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49927735631487652590081470647789253444921041 : Int) * 3 ≤ (4 : Int) * 50951797717364231960418330772544352050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54023983974993970071428911146809647865236877 rfl
  have hBridge42 : (q11EdgeS003G006082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50951797717364231960418330772544352050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50951797717364231960418330772544352049999999 rfl
  have hInt45 : (2 : Int) * 50951797717364231960418330772544352050000000 ≤ (49927735631487652590081470647789253444921041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47879611459734493849407750398279056234763123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G006082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G006082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49927735631487652590081470647789253444921041 : Int) - (Nat.log2 25475898858682115980209165386272176025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G006082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G006082P06LogDown_exact : rdn (q11EdgeS003G006082P06LogArgument / pow2z q11EdgeS003G006082P06LogK) = q11EdgeS003G006082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P06LogArgument = N3.frac (49927735631487652590081470647789253444921041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50951797717364231960418330772544352050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49927735631487652590081470647789253444921041 : Int) * 1 * (50951797717364231960418330772544352050000000 : Int) = (49927735631487652590081470647789253444921041 : Int) * 25475898858682115980209165386272176025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P06LogArgument / pow2z q11EdgeS003G006082P06LogK) = N3.frac (49927735631487652590081470647789253444921041) (50951797717364231960418330772544352050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50951797717364231960418330772544352050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1077412934080 : Int) * 50951797717364231960418330772544352050000000 ≤ (49927735631487652590081470647789253444921041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30740459245636082543763781901986485702434816 rfl
  have hInt18 : (49927735631487652590081470647789253444921041 : Int) * 1099511627776 < ((1077412934080 : Int)+1) * 50951797717364231960418330772544352050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20211338471728149416654548870557866347565183 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082P06LogArgument / pow2z q11EdgeS003G006082P06LogK)) = N3.frac (1077412934080) 1099511627776 := root129_rdn_cert (1077412934080 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P06LogDown = N3.frac (16834577095) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077412934080 : Int) * 17179869184 = (16834577095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082P06LogArgument / pow2z q11EdgeS003G006082P06LogK)) = q11EdgeS003G006082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P06LogUp_exact : rup (q11EdgeS003G006082P06LogArgument / pow2z q11EdgeS003G006082P06LogK) = q11EdgeS003G006082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P06LogArgument = N3.frac (49927735631487652590081470647789253444921041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50951797717364231960418330772544352050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49927735631487652590081470647789253444921041 : Int) * 1 * (50951797717364231960418330772544352050000000 : Int) = (49927735631487652590081470647789253444921041 : Int) * 25475898858682115980209165386272176025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P06LogArgument / pow2z q11EdgeS003G006082P06LogK) = N3.frac (49927735631487652590081470647789253444921041) (50951797717364231960418330772544352050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50951797717364231960418330772544352050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1077412934081 : Int)-1) * 50951797717364231960418330772544352050000000 < (49927735631487652590081470647789253444921041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30740459245636082543763781901986485702434815 rfl
  have hInt18 : (49927735631487652590081470647789253444921041 : Int) * 1099511627776 ≤ (1077412934081 : Int) * 50951797717364231960418330772544352050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20211338471728149416654548870557866347565184 rfl
  have hBridge19 : (rup (q11EdgeS003G006082P06LogArgument / pow2z q11EdgeS003G006082P06LogK)) = N3.frac (1077412934081) 1099511627776 := root129_rup_cert (1077412934081 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P06LogUp = N3.frac (1077412934081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077412934081 : Int) * 1099511627776 = (1077412934081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082P06LogArgument / pow2z q11EdgeS003G006082P06LogK)) = q11EdgeS003G006082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P06LogY_exact : logCoordinate q11EdgeS003G006082P06LogDown = q11EdgeS003G006082P06LogY := by
  have hBridge1 : q11EdgeS003G006082P06LogDown = N3.frac (16834577095) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((16834577095 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-345292089 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082P06LogDown - (1 : Rat)) = N3.frac (-345292089) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((16834577095 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (34014446279 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082P06LogDown + (1 : Rat)) = N3.frac (34014446279) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345292089 : Int) * 17179869184 * (34014446279 : Int) = (-345292089 : Int) * 17179869184 * (34014446279 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082P06LogDown - (1 : Rat)) / (q11EdgeS003G006082P06LogDown + (1 : Rat))) = N3.frac (-345292089) (34014446279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082P06LogDown = ((q11EdgeS003G006082P06LogDown - (1 : Rat)) / (q11EdgeS003G006082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082P06LogDown = N3.frac (-345292089) (34014446279) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt23 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345292089 : Int) * 34014446279 = (-345292089 : Int) * 34014446279 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082P06LogDown = q11EdgeS003G006082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082P06LogH0 : Rat := ((798196286398578513612837063887790015605951129459633841399439423906067306981939662861258305840961925712185932 : Rat) / 798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385)
def q11EdgeS003G006082P06LogH1 : Rat := ((689913791723616127405460999221056246430150058714377905661819370717248260964692868372321 : Rat) / 2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955)
def q11EdgeS003G006082P06LogH2 : Rat := ((119262285149692288101426150925064425488943822337175825247467915872 : Rat) / 596267532837655740449523335624351635943282341058280596688091453585)
def q11EdgeS003G006082P06LogH3 : Rat := ((14725875254888565299129449363878874855613911 : Rat) / 103072864827062084361737472742090895034190637)
def q11EdgeS003G006082P06LogH4 : Rat := ((12727881151977280259540 : Rat) / 114541273011030717638259)
def q11EdgeS003G006082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P06LogP1 : Rat := ((119226626725983921 : Rat) / 1156982555666976945841)
def q11EdgeS003G006082P06LogP2 : Rat := ((14214988520457103389213745550534241 : Rat) / 1338608634117689407295291853793388247197281)
def q11EdgeS003G006082P06LogP3 : Rat := ((1694805130242685517880556305616494153774017925938961 : Rat) / 1548746838539365559609151521102212041411122963787741809579458321)
def q11EdgeS003G006082P06LogP4 : Rat := ((202065898636727229260461913162521324315938071803658683773040513446081 : Rat) / 1791873075334426069485491322664907415041759701431878606760813236894159862551733792961)
def q11EdgeS003G006082P06LogP5 : Rat := ((24091635470811580619733137613848477140129795599093323483060243570734896596145106463601 : Rat) / 2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201)
def q11EdgeS003G006082P06LogP6 : Rat := ((2872364429496926221420243368614318023190106065419841075970156022830366768314426732464916915633497759521 : Rat) / 2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041)
theorem q11EdgeS003G006082P06LogH6_exact : hsum (q11EdgeS003G006082P06LogY ^ 2) 6 0 = q11EdgeS003G006082P06LogH6 := by
  have hBridge1 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt2 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge6 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge8 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082P06LogH5_exact : hsum (q11EdgeS003G006082P06LogY ^ 2) 5 1 = q11EdgeS003G006082P06LogH5 := by
  have hBridge1 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt2 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge6 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge8 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119226626725983921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1156982555666976945841 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH6)) = q11EdgeS003G006082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 5 0 q11EdgeS003G006082P06LogH6 q11EdgeS003G006082P06LogH5 q11EdgeS003G006082P06LogH6_exact hBridge32
theorem q11EdgeS003G006082P06LogH4_exact : hsum (q11EdgeS003G006082P06LogY ^ 2) 4 2 = q11EdgeS003G006082P06LogH4 := by
  have hBridge1 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt2 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge6 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge8 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P06LogH4 = N3.frac (12727881151977280259540) (114541273011030717638259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12726808112336746404251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119226626725983921 : Int) * (1 : Int) * (12726808112336746404251 : Int) = (119226626725983921 : Int) * 1156982555666976945841 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH5) = N3.frac (119226626725983921) (12726808112336746404251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12726808112336746404251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114541273011030717638259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12726808112336746404251 + (119226626725983921 : Int) * 9) * (114541273011030717638259 : Int) = (12727881151977280259540 : Int) * 9 * 12726808112336746404251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH5)) = N3.frac (12727881151977280259540) (114541273011030717638259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114541273011030717638259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114541273011030717638259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12727881151977280259540 : Int) * 114541273011030717638259 = (12727881151977280259540 : Int) * 114541273011030717638259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH5)) = q11EdgeS003G006082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 4 1 q11EdgeS003G006082P06LogH5 q11EdgeS003G006082P06LogH4 q11EdgeS003G006082P06LogH5_exact hBridge32
theorem q11EdgeS003G006082P06LogH3_exact : hsum (q11EdgeS003G006082P06LogY ^ 2) 3 3 = q11EdgeS003G006082P06LogH3 := by
  have hBridge1 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt2 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge6 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge8 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P06LogH3 = N3.frac (14725875254888565299129449363878874855613911) (103072864827062084361737472742090895034190637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P06LogH4 = N3.frac (12727881151977280259540) (114541273011030717638259) := rfl
  have hInt19 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114541273011030717638259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14724694975294583480248210391727270719170091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119226626725983921 : Int) * (12727881151977280259540 : Int) * (14724694975294583480248210391727270719170091 : Int) = (168611370568831268748424593086305206260 : Int) * 1156982555666976945841 * 114541273011030717638259 := rfl
  have hBridge23 : ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH4) = N3.frac (168611370568831268748424593086305206260) (14724694975294583480248210391727270719170091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14724694975294583480248210391727270719170091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103072864827062084361737472742090895034190637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14724694975294583480248210391727270719170091 + (168611370568831268748424593086305206260 : Int) * 7) * (103072864827062084361737472742090895034190637 : Int) = (14725875254888565299129449363878874855613911 : Int) * 7 * 14724694975294583480248210391727270719170091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH4)) = N3.frac (14725875254888565299129449363878874855613911) (103072864827062084361737472742090895034190637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103072864827062084361737472742090895034190637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103072864827062084361737472742090895034190637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14725875254888565299129449363878874855613911 : Int) * 103072864827062084361737472742090895034190637 = (14725875254888565299129449363878874855613911 : Int) * 103072864827062084361737472742090895034190637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH4)) = q11EdgeS003G006082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 3 2 q11EdgeS003G006082P06LogH4 q11EdgeS003G006082P06LogH3 q11EdgeS003G006082P06LogH4_exact hBridge32
theorem q11EdgeS003G006082P06LogH2_exact : hsum (q11EdgeS003G006082P06LogY ^ 2) 2 4 = q11EdgeS003G006082P06LogH2 := by
  have hBridge1 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt2 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge6 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge8 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P06LogH2 = N3.frac (119262285149692288101426150925064425488943822337175825247467915872) (596267532837655740449523335624351635943282341058280596688091453585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P06LogH3 = N3.frac (14725875254888565299129449363878874855613911) (103072864827062084361737472742090895034190637) := rfl
  have hInt19 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103072864827062084361737472742090895034190637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119253506567531148089904667124870327188656468211656119337618290717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119226626725983921 : Int) * (14725875254888565299129449363878874855613911 : Int) * (119253506567531148089904667124870327188656468211656119337618290717 : Int) = (1755716432228002304296760038819660057470825103941181969925031 : Int) * 1156982555666976945841 * 103072864827062084361737472742090895034190637 := rfl
  have hBridge23 : ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH3) = N3.frac (1755716432228002304296760038819660057470825103941181969925031) (119253506567531148089904667124870327188656468211656119337618290717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119253506567531148089904667124870327188656468211656119337618290717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (596267532837655740449523335624351635943282341058280596688091453585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119253506567531148089904667124870327188656468211656119337618290717 + (1755716432228002304296760038819660057470825103941181969925031 : Int) * 5) * (596267532837655740449523335624351635943282341058280596688091453585 : Int) = (119262285149692288101426150925064425488943822337175825247467915872 : Int) * 5 * 119253506567531148089904667124870327188656468211656119337618290717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH3)) = N3.frac (119262285149692288101426150925064425488943822337175825247467915872) (596267532837655740449523335624351635943282341058280596688091453585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (596267532837655740449523335624351635943282341058280596688091453585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (596267532837655740449523335624351635943282341058280596688091453585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119262285149692288101426150925064425488943822337175825247467915872 : Int) * 596267532837655740449523335624351635943282341058280596688091453585 = (119262285149692288101426150925064425488943822337175825247467915872 : Int) * 596267532837655740449523335624351635943282341058280596688091453585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH3)) = q11EdgeS003G006082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 2 3 q11EdgeS003G006082P06LogH3 q11EdgeS003G006082P06LogH2 q11EdgeS003G006082P06LogH3_exact hBridge32
theorem q11EdgeS003G006082P06LogH1_exact : hsum (q11EdgeS003G006082P06LogY ^ 2) 1 5 = q11EdgeS003G006082P06LogH1 := by
  have hBridge1 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt2 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge6 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge8 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P06LogH1 = N3.frac (689913791723616127405460999221056246430150058714377905661819370717248260964692868372321) (2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P06LogH2 = N3.frac (119262285149692288101426150925064425488943822337175825247467915872) (596267532837655740449523335624351635943282341058280596688091453585) := rfl
  have hInt19 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (596267532837655740449523335624351635943282341058280596688091453585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (689871134003754036751914159225989354791077485051273263602913096204251547082417510289985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119226626725983921 : Int) * (119262285149692288101426150925064425488943822337175825247467915872 : Int) * (689871134003754036751914159225989354791077485051273263602913096204251547082417510289985 : Int) = (14219239954030217848946665022297213024191221034880686302091504332237960758452694112 : Int) * 1156982555666976945841 * 596267532837655740449523335624351635943282341058280596688091453585 := rfl
  have hBridge23 : ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH2) = N3.frac (14219239954030217848946665022297213024191221034880686302091504332237960758452694112) (689871134003754036751914159225989354791077485051273263602913096204251547082417510289985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (689871134003754036751914159225989354791077485051273263602913096204251547082417510289985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 689871134003754036751914159225989354791077485051273263602913096204251547082417510289985 + (14219239954030217848946665022297213024191221034880686302091504332237960758452694112 : Int) * 3) * (2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955 : Int) = (689913791723616127405460999221056246430150058714377905661819370717248260964692868372321 : Int) * 3 * 689871134003754036751914159225989354791077485051273263602913096204251547082417510289985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH2)) = N3.frac (689913791723616127405460999221056246430150058714377905661819370717248260964692868372321) (2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (689913791723616127405460999221056246430150058714377905661819370717248260964692868372321 : Int) * 2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955 = (689913791723616127405460999221056246430150058714377905661819370717248260964692868372321 : Int) * 2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH2)) = q11EdgeS003G006082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 1 4 q11EdgeS003G006082P06LogH2 q11EdgeS003G006082P06LogH1 q11EdgeS003G006082P06LogH2_exact hBridge32
theorem q11EdgeS003G006082P06LogH0_exact : hsum (q11EdgeS003G006082P06LogY ^ 2) 0 6 = q11EdgeS003G006082P06LogH0 := by
  have hBridge1 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt2 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge6 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge8 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P06LogH0 = N3.frac (798196286398578513612837063887790015605951129459633841399439423906067306981939662861258305840961925712185932) (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P06LogH1 = N3.frac (689913791723616127405460999221056246430150058714377905661819370717248260964692868372321) (2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955) := rfl
  have hInt19 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119226626725983921 : Int) * (689913791723616127405460999221056246430150058714377905661819370717248260964692868372321 : Int) * (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 : Int) = (27418698039646598352409144461455765815057231906373255874949770540065478968749436882624305253540162483547 : Int) * 1156982555666976945841 * 2069613402011262110255742477677968064373232455153819790808739288612754641247252530869955 := rfl
  have hBridge23 : ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH1) = N3.frac (27418698039646598352409144461455765815057231906373255874949770540065478968749436882624305253540162483547) (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 + (27418698039646598352409144461455765815057231906373255874949770540065478968749436882624305253540162483547 : Int) * 1) * (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 : Int) = (798196286398578513612837063887790015605951129459633841399439423906067306981939662861258305840961925712185932 : Int) * 1 * 798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH1)) = N3.frac (798196286398578513612837063887790015605951129459633841399439423906067306981939662861258305840961925712185932) (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (798196286398578513612837063887790015605951129459633841399439423906067306981939662861258305840961925712185932 : Int) * 798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 = (798196286398578513612837063887790015605951129459633841399439423906067306981939662861258305840961925712185932 : Int) * 798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P06LogY ^ 2) * q11EdgeS003G006082P06LogH1)) = q11EdgeS003G006082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 0 5 q11EdgeS003G006082P06LogH1 q11EdgeS003G006082P06LogH0 q11EdgeS003G006082P06LogH1_exact hBridge32
theorem q11EdgeS003G006082P06LogP0_exact : (q11EdgeS003G006082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P06LogP0 := by
  have hBridge1 : q11EdgeS003G006082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082P06LogP1_exact : (q11EdgeS003G006082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P06LogP1 := by
  have hBridge1 : q11EdgeS003G006082P06LogP1 = N3.frac (119226626725983921) (1156982555666976945841) := rfl
  have hBridge2 : q11EdgeS003G006082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt4 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge8 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge10 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119226626725983921 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 1 * 1156982555666976945841 := rfl
  have hBridge15 : (q11EdgeS003G006082P06LogP0 * (q11EdgeS003G006082P06LogY ^ 2)) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119226626725983921 : Int) * 1156982555666976945841 = (119226626725983921 : Int) * 1156982555666976945841 := rfl
  have hBridge19 : (q11EdgeS003G006082P06LogP0 * (q11EdgeS003G006082P06LogY ^ 2)) = q11EdgeS003G006082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 0 q11EdgeS003G006082P06LogP0 q11EdgeS003G006082P06LogP1 q11EdgeS003G006082P06LogP0_exact hBridge19
theorem q11EdgeS003G006082P06LogP2_exact : (q11EdgeS003G006082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P06LogP2 := by
  have hBridge1 : q11EdgeS003G006082P06LogP2 = N3.frac (14214988520457103389213745550534241) (1338608634117689407295291853793388247197281) := rfl
  have hBridge2 : q11EdgeS003G006082P06LogP1 = N3.frac (119226626725983921) (1156982555666976945841) := rfl
  have hBridge3 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt4 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge8 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge10 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge9.trans hBridge8
  have hInt11 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1338608634117689407295291853793388247197281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119226626725983921 : Int) * (119226626725983921 : Int) * (1338608634117689407295291853793388247197281 : Int) = (14214988520457103389213745550534241 : Int) * 1156982555666976945841 * 1156982555666976945841 := rfl
  have hBridge15 : (q11EdgeS003G006082P06LogP1 * (q11EdgeS003G006082P06LogY ^ 2)) = N3.frac (14214988520457103389213745550534241) (1338608634117689407295291853793388247197281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1338608634117689407295291853793388247197281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1338608634117689407295291853793388247197281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14214988520457103389213745550534241 : Int) * 1338608634117689407295291853793388247197281 = (14214988520457103389213745550534241 : Int) * 1338608634117689407295291853793388247197281 := rfl
  have hBridge19 : (q11EdgeS003G006082P06LogP1 * (q11EdgeS003G006082P06LogY ^ 2)) = q11EdgeS003G006082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 1 q11EdgeS003G006082P06LogP1 q11EdgeS003G006082P06LogP2 q11EdgeS003G006082P06LogP1_exact hBridge19
theorem q11EdgeS003G006082P06LogP3_exact : (q11EdgeS003G006082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P06LogP3 := by
  have hBridge1 : q11EdgeS003G006082P06LogP3 = N3.frac (1694805130242685517880556305616494153774017925938961) (1548746838539365559609151521102212041411122963787741809579458321) := rfl
  have hBridge2 : q11EdgeS003G006082P06LogP2 = N3.frac (14214988520457103389213745550534241) (1338608634117689407295291853793388247197281) := rfl
  have hBridge3 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt4 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge8 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge10 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge9.trans hBridge8
  have hInt11 : (1338608634117689407295291853793388247197281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1548746838539365559609151521102212041411122963787741809579458321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14214988520457103389213745550534241 : Int) * (119226626725983921 : Int) * (1548746838539365559609151521102212041411122963787741809579458321 : Int) = (1694805130242685517880556305616494153774017925938961 : Int) * 1338608634117689407295291853793388247197281 * 1156982555666976945841 := rfl
  have hBridge15 : (q11EdgeS003G006082P06LogP2 * (q11EdgeS003G006082P06LogY ^ 2)) = N3.frac (1694805130242685517880556305616494153774017925938961) (1548746838539365559609151521102212041411122963787741809579458321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1548746838539365559609151521102212041411122963787741809579458321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1548746838539365559609151521102212041411122963787741809579458321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1694805130242685517880556305616494153774017925938961 : Int) * 1548746838539365559609151521102212041411122963787741809579458321 = (1694805130242685517880556305616494153774017925938961 : Int) * 1548746838539365559609151521102212041411122963787741809579458321 := rfl
  have hBridge19 : (q11EdgeS003G006082P06LogP2 * (q11EdgeS003G006082P06LogY ^ 2)) = q11EdgeS003G006082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 2 q11EdgeS003G006082P06LogP2 q11EdgeS003G006082P06LogP3 q11EdgeS003G006082P06LogP2_exact hBridge19
theorem q11EdgeS003G006082P06LogP4_exact : (q11EdgeS003G006082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P06LogP4 := by
  have hBridge1 : q11EdgeS003G006082P06LogP4 = N3.frac (202065898636727229260461913162521324315938071803658683773040513446081) (1791873075334426069485491322664907415041759701431878606760813236894159862551733792961) := rfl
  have hBridge2 : q11EdgeS003G006082P06LogP3 = N3.frac (1694805130242685517880556305616494153774017925938961) (1548746838539365559609151521102212041411122963787741809579458321) := rfl
  have hBridge3 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt4 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge8 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge10 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge9.trans hBridge8
  have hInt11 : (1548746838539365559609151521102212041411122963787741809579458321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1791873075334426069485491322664907415041759701431878606760813236894159862551733792961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1694805130242685517880556305616494153774017925938961 : Int) * (119226626725983921 : Int) * (1791873075334426069485491322664907415041759701431878606760813236894159862551733792961 : Int) = (202065898636727229260461913162521324315938071803658683773040513446081 : Int) * 1548746838539365559609151521102212041411122963787741809579458321 * 1156982555666976945841 := rfl
  have hBridge15 : (q11EdgeS003G006082P06LogP3 * (q11EdgeS003G006082P06LogY ^ 2)) = N3.frac (202065898636727229260461913162521324315938071803658683773040513446081) (1791873075334426069485491322664907415041759701431878606760813236894159862551733792961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1791873075334426069485491322664907415041759701431878606760813236894159862551733792961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1791873075334426069485491322664907415041759701431878606760813236894159862551733792961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202065898636727229260461913162521324315938071803658683773040513446081 : Int) * 1791873075334426069485491322664907415041759701431878606760813236894159862551733792961 = (202065898636727229260461913162521324315938071803658683773040513446081 : Int) * 1791873075334426069485491322664907415041759701431878606760813236894159862551733792961 := rfl
  have hBridge19 : (q11EdgeS003G006082P06LogP3 * (q11EdgeS003G006082P06LogY ^ 2)) = q11EdgeS003G006082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 3 q11EdgeS003G006082P06LogP3 q11EdgeS003G006082P06LogP4 q11EdgeS003G006082P06LogP3_exact hBridge19
theorem q11EdgeS003G006082P06LogP5_exact : (q11EdgeS003G006082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P06LogP5 := by
  have hBridge1 : q11EdgeS003G006082P06LogP5 = N3.frac (24091635470811580619733137613848477140129795599093323483060243570734896596145106463601) (2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201) := rfl
  have hBridge2 : q11EdgeS003G006082P06LogP4 = N3.frac (202065898636727229260461913162521324315938071803658683773040513446081) (1791873075334426069485491322664907415041759701431878606760813236894159862551733792961) := rfl
  have hBridge3 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt4 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge8 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge10 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge9.trans hBridge8
  have hInt11 : (1791873075334426069485491322664907415041759701431878606760813236894159862551733792961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202065898636727229260461913162521324315938071803658683773040513446081 : Int) * (119226626725983921 : Int) * (2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201 : Int) = (24091635470811580619733137613848477140129795599093323483060243570734896596145106463601 : Int) * 1791873075334426069485491322664907415041759701431878606760813236894159862551733792961 * 1156982555666976945841 := rfl
  have hBridge15 : (q11EdgeS003G006082P06LogP4 * (q11EdgeS003G006082P06LogY ^ 2)) = N3.frac (24091635470811580619733137613848477140129795599093323483060243570734896596145106463601) (2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24091635470811580619733137613848477140129795599093323483060243570734896596145106463601 : Int) * 2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201 = (24091635470811580619733137613848477140129795599093323483060243570734896596145106463601 : Int) * 2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201 := rfl
  have hBridge19 : (q11EdgeS003G006082P06LogP4 * (q11EdgeS003G006082P06LogY ^ 2)) = q11EdgeS003G006082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 4 q11EdgeS003G006082P06LogP4 q11EdgeS003G006082P06LogP5 q11EdgeS003G006082P06LogP4_exact hBridge19
theorem q11EdgeS003G006082P06LogP6_exact : (q11EdgeS003G006082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P06LogP6 := by
  have hBridge1 : q11EdgeS003G006082P06LogP6 = N3.frac (2872364429496926221420243368614318023190106065419841075970156022830366768314426732464916915633497759521) (2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041) := rfl
  have hBridge2 : q11EdgeS003G006082P06LogP5 = N3.frac (24091635470811580619733137613848477140129795599093323483060243570734896596145106463601) (2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201) := rfl
  have hBridge3 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hInt4 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge8 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge10 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge9.trans hBridge8
  have hInt11 : (2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24091635470811580619733137613848477140129795599093323483060243570734896596145106463601 : Int) * (119226626725983921 : Int) * (2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041 : Int) = (2872364429496926221420243368614318023190106065419841075970156022830366768314426732464916915633497759521 : Int) * 2073165890131269784453206895437217038545807979812279138035232400352018809098625749154222549443398404025201 * 1156982555666976945841 := rfl
  have hBridge15 : (q11EdgeS003G006082P06LogP5 * (q11EdgeS003G006082P06LogY ^ 2)) = N3.frac (2872364429496926221420243368614318023190106065419841075970156022830366768314426732464916915633497759521) (2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2872364429496926221420243368614318023190106065419841075970156022830366768314426732464916915633497759521 : Int) * 2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041 = (2872364429496926221420243368614318023190106065419841075970156022830366768314426732464916915633497759521 : Int) * 2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041 := rfl
  have hBridge19 : (q11EdgeS003G006082P06LogP5 * (q11EdgeS003G006082P06LogY ^ 2)) = q11EdgeS003G006082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06LogY ^ 2) 5 q11EdgeS003G006082P06LogP5 q11EdgeS003G006082P06LogP6 q11EdgeS003G006082P06LogP5_exact hBridge19
def q11EdgeS003G006082P06LogPositive : QI := ⟨((739799592973 : Rat) / 1099511627776), ((46237474561 : Rat) / 68719476736)⟩
theorem q11EdgeS003G006082P06LogPositive_exact : logPos q11EdgeS003G006082P06LogArgument q11EdgeS003G006082P06LogK = q11EdgeS003G006082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082P06LogArgument q11EdgeS003G006082P06LogK q11EdgeS003G006082P06LogDown q11EdgeS003G006082P06LogUp q11EdgeS003G006082P06LogY q11EdgeS003G006082P06LogH0 q11EdgeS003G006082P06LogP6 q11EdgeS003G006082P06LogPositive
    q11EdgeS003G006082P06LogDown_exact q11EdgeS003G006082P06LogUp_exact q11EdgeS003G006082P06LogY_exact q11EdgeS003G006082P06LogH0_exact q11EdgeS003G006082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P06LogDown = N3.frac (16834577095) (17179869184) := rfl
  have hBridge5 : q11EdgeS003G006082P06LogUp = N3.frac (1077412934081) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082P06LogY = N3.frac (-345292089) (34014446279) := rfl
  have hBridge7 : q11EdgeS003G006082P06LogH0 = N3.frac (798196286398578513612837063887790015605951129459633841399439423906067306981939662861258305840961925712185932) (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385) := rfl
  have hBridge8 : q11EdgeS003G006082P06LogP6 = N3.frac (2872364429496926221420243368614318023190106065419841075970156022830366768314426732464916915633497759521) (2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (16834577095 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16834577094 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (34014446279 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34014446278 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345292089 : Int) * 1 < (0 : Int) * 34014446279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345292088 rfl
  have hBridge16 : q11EdgeS003G006082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G006082P06LogY) = N3.frac (345292089) (34014446279) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345292089) (34014446279))
  have hInt18 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345292089 : Int) * (798196286398578513612837063887790015605951129459633841399439423906067306981939662861258305840961925712185932 : Int) * (27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415 : Int) = (-275610863162607461595891447006441476081921466323026410271907122109482520202398231461319597592426645098623493216691948 : Int) * 34014446279 * 798168867700538867014484654743328559840136072227727468143564474135527241502970913424375681535708385549702385 := rfl
  have hBridge22 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogH0) = N3.frac (-275610863162607461595891447006441476081921466323026410271907122109482520202398231461319597592426645098623493216691948) (27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-275610863162607461595891447006441476081921466323026410271907122109482520202398231461319597592426645098623493216691948 : Int) * (27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415 : Int) = (-551221726325214923191782894012882952163842932646052820543814244218965040404796462922639195184853290197246986433383896 : Int) * 1 * 27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogH0)) = N3.frac (-551221726325214923191782894012882952163842932646052820543814244218965040404796462922639195184853290197246986433383896) (27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81587621263184955570293410250342772928612443909423447827555272972658959073726554944622379768845206888539650001213765154918990832129078439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345292089 : Int) * (2872364429496926221420243368614318023190106065419841075970156022830366768314426732464916915633497759521 : Int) * (81587621263184955570293410250342772928612443909423447827555272972658959073726554944622379768845206888539650001213765154918990832129078439 : Int) = (991804714230286874073072379637234905537662167460387587169742874779029034067467415290255281010527199761825729369 : Int) * 34014446279 * 2398616769885679654232463075232375530643058859756528915846040986574160984998422144816428918614800858288569819385057323776139041 := rfl
  have hBridge32 : ((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) = N3.frac (991804714230286874073072379637234905537662167460387587169742874779029034067467415290255281010527199761825729369) (81587621263184955570293410250342772928612443909423447827555272972658959073726554944622379768845206888539650001213765154918990832129078439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (34014446279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345292089 : Int) * (-345292089 : Int) * (1156982555666976945841 : Int) = (119226626725983921 : Int) * 34014446279 * 34014446279 := rfl
  have hBridge37 : (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) = N3.frac (119226626725983921) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G006082P06LogY ^ 2) = (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogY) := pow_two q11EdgeS003G006082P06LogY
  have hBridge39 : (q11EdgeS003G006082P06LogY ^ 2) = N3.frac (119226626725983921) (1156982555666976945841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1156982555666976945841 - (119226626725983921 : Int) * 1) * (1156982555666976945841 : Int) = (1156863329040250961920 : Int) * 1 * 1156982555666976945841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2)) = N3.frac (1156863329040250961920) (1156982555666976945841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (81587621263184955570293410250342772928612443909423447827555272972658959073726554944622379768845206888539650001213765154918990832129078439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1156982555666976945841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (81579213688828573815522556888562573417126859643621474410501912408971544052708919514872789315521151699925435449364255358978859650965831680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1156863329040250961920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (991804714230286874073072379637234905537662167460387587169742874779029034067467415290255281010527199761825729369 : Int) * 1156982555666976945841 * (81579213688828573815522556888562573417126859643621474410501912408971544052708919514872789315521151699925435449364255358978859650965831680 : Int) = (991804714230286874073072379637234905537662167460387587169742874779029034067467415290255281010527199761825729369 : Int) * 81587621263184955570293410250342772928612443909423447827555272972658959073726554944622379768845206888539650001213765154918990832129078439 * (1156863329040250961920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) / ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2))) = N3.frac (991804714230286874073072379637234905537662167460387587169742874779029034067467415290255281010527199761825729369) (81579213688828573815522556888562573417126859643621474410501912408971544052708919514872789315521151699925435449364255358978859650965831680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (81579213688828573815522556888562573417126859643621474410501912408971544052708919514872789315521151699925435449364255358978859650965831680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (40789606844414286907761278444281286708563429821810737205250956204485772026354459757436394657760575849962717724682127679489429825482915840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (991804714230286874073072379637234905537662167460387587169742874779029034067467415290255281010527199761825729369 : Int) * (40789606844414286907761278444281286708563429821810737205250956204485772026354459757436394657760575849962717724682127679489429825482915840 : Int) = (991804714230286874073072379637234905537662167460387587169742874779029034067467415290255281010527199761825729369 : Int) * 1 * 81579213688828573815522556888562573417126859643621474410501912408971544052708919514872789315521151699925435449364255358978859650965831680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) / ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2)))) = N3.frac (991804714230286874073072379637234905537662167460387587169742874779029034067467415290255281010527199761825729369) (40789606844414286907761278444281286708563429821810737205250956204485772026354459757436394657760575849962717724682127679489429825482915840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G006082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G006082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G006082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G006082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1077412934081 : Int) * 17179869184 - (16834577095 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS003G006082P06LogUp - q11EdgeS003G006082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077412934080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (16834577095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (1077412934080 : Int) = (1 : Int) * 1099511627776 * (16834577095 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G006082P06LogUp - q11EdgeS003G006082P06LogDown) / q11EdgeS003G006082P06LogDown) = N3.frac (1) (1077412934080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (40789606844414286907761278444281286708563429821810737205250956204485772026354459757436394657760575849962717724682127679489429825482915840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (89737135057711431197074812577418830758839545607983621851552103649868698457979811466360068247073266869917978994300680894876745616062414848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-551221726325214923191782894012882952163842932646052820543814244218965040404796462922639195184853290197246986433383896 : Int) * 40789606844414286907761278444281286708563429821810737205250956204485772026354459757436394657760575849962717724682127679489429825482915840 - (991804714230286874073072379637234905537662167460387587169742874779029034067467415290255281010527199761825729369 : Int) * 27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415) * (89737135057711431197074812577418830758839545607983621851552103649868698457979811466360068247073266869917978994300680894876745616062414848 : Int) = (-1821966289588292221142625472319531646778068778447805110965231993836164305461044589569336435640674919358242760004642304306452835486996727 : Int) * 27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415 * 40789606844414286907761278444281286708563429821810737205250956204485772026354459757436394657760575849962717724682127679489429825482915840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) / ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2))))) = N3.frac (-1821966289588292221142625472319531646778068778447805110965231993836164305461044589569336435640674919358242760004642304306452835486996727) (89737135057711431197074812577418830758839545607983621851552103649868698457979811466360068247073266869917978994300680894876745616062414848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G006082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (89737135057711431197074812577418830758839545607983621851552103649868698457979811466360068247073266869917978994300680894876745616062414848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1821966289588292221142625472319531646778068778447805110965231993836164305461044589569336435640674919358242760004642304306452835486996727 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 89737135057711431197074812577418830758839545607983621851552103649868698457979811466360068247073266869917978994300680894876745616062414848) * (42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000 : Int) = (28790986951442437850455832771439945796284147638639542643996505640637253055992600257275765437458046038748506752652811320987816371478828717682550338386333 : Int) * 89737135057711431197074812577418830758839545607983621851552103649868698457979811466360068247073266869917978994300680894876745616062414848 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) / ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2))))) + ((q11EdgeS003G006082P06LogK : Rat) * L2.lo)) = N3.frac (28790986951442437850455832771439945796284147638639542643996505640637253055992600257275765437458046038748506752652811320987816371478828717682550338386333) (42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (40789606844414286907761278444281286708563429821810737205250956204485772026354459757436394657760575849962717724682127679489429825482915840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-551221726325214923191782894012882952163842932646052820543814244218965040404796462922639195184853290197246986433383896 : Int) * 40789606844414286907761278444281286708563429821810737205250956204485772026354459757436394657760575849962717724682127679489429825482915840 + (991804714230286874073072379637234905537662167460387587169742874779029034067467415290255281010527199761825729369 : Int) * 27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415) * (448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240 : Int) = (-9109831447941461105713105541893945167579114284646673535658238140613137398778305213503437039564625112508077414407029289933869417268937517 : Int) * 27149272071970237551415713403636811832328745256840099819421957665055776321443863353572986548710365100490171659020675415 * 40789606844414286907761278444281286708563429821810737205250956204485772026354459757436394657760575849962717724682127679489429825482915840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) / ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2))))) = N3.frac (-9109831447941461105713105541893945167579114284646673535658238140613137398778305213503437039564625112508077414407029289933869417268937517) (448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1077412934080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9109831447941461105713105541893945167579114284646673535658238140613137398778305213503437039564625112508077414407029289933869417268937517 : Int) * 1077412934080 + (1 : Int) * 448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240) * (448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240 : Int) = (-9109831447525013835501254368434367997689368019355395691376654751235305920936479923087392123123593462594652667682654144059155616214450989 : Int) * 448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240 * 1077412934080 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) / ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2))))) + ((q11EdgeS003G006082P06LogUp - q11EdgeS003G006082P06LogDown) / q11EdgeS003G006082P06LogDown)) = N3.frac (-9109831447525013835501254368434367997689368019355395691376654751235305920936479923087392123123593462594652667682654144059155616214450989) (448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G006082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9109831447525013835501254368434367997689368019355395691376654751235305920936479923087392123123593462594652667682654144059155616214450989 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240) * (42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000 : Int) = (28790986951482153357072478457441899626257974040900392026134157365069762832644602929758125661931015112189855922724978117845907578619945436973701740676707 : Int) * 448685675288557155985374062887094153794197728039918109257760518249343492289899057331800341235366334349589894971503404474383728080312074240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) / ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2))))) + ((q11EdgeS003G006082P06LogUp - q11EdgeS003G006082P06LogDown) / q11EdgeS003G006082P06LogDown)) + ((q11EdgeS003G006082P06LogK : Rat) * L2.hi)) = N3.frac (28790986951482153357072478457441899626257974040900392026134157365069762832644602929758125661931015112189855922724978117845907578619945436973701740676707) (42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (739799592973 : Int) * 42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000 ≤ (28790986951442437850455832771439945796284147638639542643996505640637253055992600257275765437458046038748506752652811320987816371478828717682550338386333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42048407811878018890129917977231118846912782402265174143718626287342069752504529845539489044704198424092825871612206304833688227883676990216613981585408 rfl
  have hInt115 : (28790986951442437850455832771439945796284147638639542643996505640637253055992600257275765437458046038748506752652811320987816371478828717682550338386333 : Int) * 1099511627776 < ((739799592973 : Int)+1) * 42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741592654331121504593408027473752692603449901346400912143849894579268547237125249732607707020648830621176258085918053761561718740323009783386018414591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) / ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2))))) + ((q11EdgeS003G006082P06LogK : Rat) * L2.lo))) = N3.frac (739799592973) 1099511627776 := root129_rdn_cert (739799592973 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((739799592976 : Int)-1) * 42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000 < (28790986951482153357072478457441899626257974040900392026134157365069762832644602929758125661931015112189855922724978117845907578619945436973701740676707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136068207476334733739699078740782792952588505575330060955888303177051064403312711666273192458819966299599817035743227645227700858416195770745337413631 rfl
  have hInt119 : (28790986951482153357072478457441899626257974040900392026134157365069762832644602929758125661931015112189855922724978117845907578619945436973701740676707 : Int) * 1099511627776 ≤ (739799592976 : Int) * 42790000466209140394723326004704871539516232303611575055862476181921338299741655095272096751724847254714002129698124358595249946624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42653932258732805660983626925964088746563643798036244994906587878744287235338342383605823559266027288414402312662381130950022245765583804229254662586368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) / ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2))))) + ((q11EdgeS003G006082P06LogUp - q11EdgeS003G006082P06LogDown) / q11EdgeS003G006082P06LogDown)) + ((q11EdgeS003G006082P06LogK : Rat) * L2.hi))) = N3.frac (739799592976) 1099511627776 := root129_rup_cert (739799592976 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G006082P06LogPositive.lo = N3.frac (739799592973) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G006082P06LogPositive.hi = N3.frac (46237474561) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (739799592973 : Int) * 1099511627776 = (739799592973 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) / ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2))))) + ((q11EdgeS003G006082P06LogK : Rat) * L2.lo))) = q11EdgeS003G006082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (739799592976 : Int) * 68719476736 = (46237474561 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G006082P06LogY * q11EdgeS003G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P06LogY) * q11EdgeS003G006082P06LogP6) / ((1 : Rat) - (q11EdgeS003G006082P06LogY ^ 2))))) + ((q11EdgeS003G006082P06LogUp - q11EdgeS003G006082P06LogDown) / q11EdgeS003G006082P06LogDown)) + ((q11EdgeS003G006082P06LogK : Rat) * L2.hi))) = q11EdgeS003G006082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G006082P06LogValue : QI := ⟨((739799592973 : Rat) / 1099511627776), ((46237474561 : Rat) / 68719476736)⟩
theorem q11EdgeS003G006082P06LogValue_exact : logI q11EdgeS003G006082P06LogArgument = q11EdgeS003G006082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082P06LogArgument q11EdgeS003G006082P06LogK q11EdgeS003G006082P06LogPositive q11EdgeS003G006082P06LogValue q11EdgeS003G006082P06LogK_exact q11EdgeS003G006082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P06LogArgument = N3.frac (49927735631487652590081470647789253444921041) (25475898858682115980209165386272176025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt7 : (0 : Int) * 25475898858682115980209165386272176025000000 < (49927735631487652590081470647789253444921041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49927735631487652590081470647789253444921040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P06LogPositive.lo = N3.frac (739799592973) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G006082P06LogPositive.hi = N3.frac (46237474561) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G006082P06LogValue.lo = N3.frac (739799592973) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G006082P06LogValue.hi = N3.frac (46237474561) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (739799592973 : Int) * 1099511627776 = (739799592973 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G006082P06LogPositive.lo = q11EdgeS003G006082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46237474561 : Int) * 68719476736 = (46237474561 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G006082P06LogPositive.hi = q11EdgeS003G006082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082P06AtanMagnitude : Rat := ((6977520159959381401929 : Rat) / 1114427229050000000000)
def q11EdgeS003G006082P06AtanReduced : Rat := ((1114427229050000000000 : Rat) / 6977520159959381401929)
def q11EdgeS003G006082P06AtanRatio : Rat := ((-2519811243759381401929 : Rat) / 29024507868887525607716)
def q11EdgeS003G006082P06AtanDown : Rat := ((-95455942779 : Rat) / 1099511627776)
def q11EdgeS003G006082P06AtanUp : Rat := ((-47727971389 : Rat) / 549755813888)
def q11EdgeS003G006082P06AtanIndex : Nat := 1
theorem q11EdgeS003G006082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082P06AtanArgument = q11EdgeS003G006082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082P06AtanArgument = N3.frac (6977520159959381401929) (1114427229050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (0 : Int) * 1114427229050000000000 ≤ (6977520159959381401929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6977520159959381401929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082P06AtanMagnitude = N3.frac (6977520159959381401929) (1114427229050000000000) := rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6977520159959381401929 : Int) * 1114427229050000000000 = (6977520159959381401929 : Int) * 1114427229050000000000 := rfl
  have hBridge11 : q11EdgeS003G006082P06AtanArgument = q11EdgeS003G006082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082P06AtanMagnitude = q11EdgeS003G006082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G006082P06AtanMagnitude = N3.frac (6977520159959381401929) (1114427229050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (1 : Int) * 1114427229050000000000 < (6977520159959381401929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5863092930909381401928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6977520159959381401929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6977520159959381401929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1114427229050000000000 * (6977520159959381401929 : Int) = (1114427229050000000000 : Int) * 1 * (6977520159959381401929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082P06AtanMagnitude) = N3.frac (1114427229050000000000) (6977520159959381401929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082P06AtanReduced = N3.frac (1114427229050000000000) (6977520159959381401929) := rfl
  have hInt14 : (6977520159959381401929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6977520159959381401929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114427229050000000000 : Int) * 6977520159959381401929 = (1114427229050000000000 : Int) * 6977520159959381401929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082P06AtanMagnitude) = q11EdgeS003G006082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082P06AtanIndex_exact : atIdx q11EdgeS003G006082P06AtanReduced = q11EdgeS003G006082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G006082P06AtanReduced = N3.frac (1114427229050000000000) (6977520159959381401929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6977520159959381401929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6977520159959381401928 rfl
  have hInt12 : (1 : Int) * 6977520159959381401929 ≤ (1114427229050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1937897672440618598071 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G006082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6977520159959381401929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6977520159959381401928 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1114427229050000000000 : Int) * 8 < (3 : Int) * 6977520159959381401929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12017142647478144205786 rfl
  have hBridge25 : q11EdgeS003G006082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G006082P06AtanIndex]
theorem q11EdgeS003G006082P06AtanRatio_exact : (q11EdgeS003G006082P06AtanReduced - (q11EdgeS003G006082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082P06AtanReduced * ((q11EdgeS003G006082P06AtanIndex : Rat) / 4)) = q11EdgeS003G006082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G006082P06AtanReduced = N3.frac (1114427229050000000000) (6977520159959381401929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G006082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G006082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G006082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6977520159959381401929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27910080639837525607716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1114427229050000000000 : Int) * 4 - (1 : Int) * 6977520159959381401929) * (27910080639837525607716 : Int) = (-2519811243759381401929 : Int) * 6977520159959381401929 * 4 := rfl
  have hBridge16 : (q11EdgeS003G006082P06AtanReduced - ((q11EdgeS003G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2519811243759381401929) (27910080639837525607716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6977520159959381401929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6977520159959381401929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114427229050000000000 : Int) * (1 : Int) * (6977520159959381401929 : Int) = (278606807262500000000 : Int) * 6977520159959381401929 * 4 := rfl
  have hBridge22 : (q11EdgeS003G006082P06AtanReduced * ((q11EdgeS003G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (278606807262500000000) (6977520159959381401929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6977520159959381401929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6977520159959381401929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6977520159959381401929 + (278606807262500000000 : Int) * 1) * (6977520159959381401929 : Int) = (7256126967221881401929 : Int) * 1 * 6977520159959381401929 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082P06AtanReduced * ((q11EdgeS003G006082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7256126967221881401929) (6977520159959381401929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27910080639837525607716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6977520159959381401929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29024507868887525607716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7256126967221881401929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2519811243759381401929 : Int) * 6977520159959381401929 * (29024507868887525607716 : Int) = (-2519811243759381401929 : Int) * 27910080639837525607716 * (7256126967221881401929 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082P06AtanReduced - ((q11EdgeS003G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P06AtanReduced * ((q11EdgeS003G006082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2519811243759381401929) (29024507868887525607716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082P06AtanRatio = N3.frac (-2519811243759381401929) (29024507868887525607716) := rfl
  have hInt35 : (29024507868887525607716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29024507868887525607716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2519811243759381401929 : Int) * 29024507868887525607716 = (-2519811243759381401929 : Int) * 29024507868887525607716 := rfl
  have hBridge38 : ((q11EdgeS003G006082P06AtanReduced - ((q11EdgeS003G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P06AtanReduced * ((q11EdgeS003G006082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082P06AtanDown_exact : rdn q11EdgeS003G006082P06AtanRatio = q11EdgeS003G006082P06AtanDown := by
  have hBridge1 : q11EdgeS003G006082P06AtanRatio = N3.frac (-2519811243759381401929) (29024507868887525607716) := rfl
  have hInt2 : 0 < (29024507868887525607716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-95455942779 : Int) * 29024507868887525607716 ≤ (-2519811243759381401929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7018311891260000502860 rfl
  have hInt4 : (-2519811243759381401929 : Int) * 1099511627776 < ((-95455942779 : Int)+1) * 29024507868887525607716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22006195977627525104855 rfl
  have hBridge5 : (rdn q11EdgeS003G006082P06AtanRatio) = N3.frac (-95455942779) 1099511627776 := root129_rdn_cert (-95455942779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-95455942779 : Int) * 1099511627776 = (-95455942779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082P06AtanRatio) = q11EdgeS003G006082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082P06AtanUp_exact : rup q11EdgeS003G006082P06AtanRatio = q11EdgeS003G006082P06AtanUp := by
  have hBridge1 : q11EdgeS003G006082P06AtanRatio = N3.frac (-2519811243759381401929) (29024507868887525607716) := rfl
  have hInt2 : 0 < (29024507868887525607716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-95455942778 : Int)-1) * 29024507868887525607716 < (-2519811243759381401929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7018311891260000502859 rfl
  have hInt4 : (-2519811243759381401929 : Int) * 1099511627776 ≤ (-95455942778 : Int) * 29024507868887525607716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22006195977627525104856 rfl
  have hBridge5 : (rup q11EdgeS003G006082P06AtanRatio) = N3.frac (-95455942778) 1099511627776 := root129_rup_cert (-95455942778 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P06AtanUp = N3.frac (-47727971389) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-95455942778 : Int) * 549755813888 = (-47727971389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082P06AtanRatio) = q11EdgeS003G006082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082P06AtanH0 : Rat := ((991679716403792796086269845323514280256356485631607023801971047015862478693536361959415252220429291981451534495316743353077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G006082P06AtanH1 : Rat := ((818655993222683537194759154584296238886861615866000930552226278853758738795763699276237346721449289 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G006082P06AtanH2 : Rat := ((135319058131574559776652653680421163084546286493305026023341058296414049477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G006082P06AtanH3 : Rat := ((15982855167752226985680443789443084136185790962455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G006082P06AtanH4 : Rat := ((13216177482654471421582367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G006082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P06AtanP1 : Rat := ((9111837011827722242841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G006082P06AtanP2 : Rat := ((83025573730113554455978231287795735375751281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G006082P06AtanP3 : Rat := ((756515495642280124825796819774372265406939039982752867194698829321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G006082P06AtanP4 : Rat := ((6893245893214521960614394256734227865305470591831154076710112113197279326362095173140961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G006082P06AtanP5 : Rat := ((62810133061421527914584558388248168534130594016142187746868183176542325871371500905645856593907707461566110201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G006082P06AtanP6 : Rat := ((572315695146884758535022698508311189646123057379680656287461036206544152835256105112302253373516297106026879509420460752967889321041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G006082P06AtanH6_exact : hsum (-q11EdgeS003G006082P06AtanDown ^ 2) 6 0 = q11EdgeS003G006082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge8 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (-9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082P06AtanH5_exact : hsum (-q11EdgeS003G006082P06AtanDown ^ 2) 5 1 = q11EdgeS003G006082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge8 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (-9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9111837011827722242841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH6)) = q11EdgeS003G006082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P06AtanDown ^ 2) 5 0 q11EdgeS003G006082P06AtanH6 q11EdgeS003G006082P06AtanH5 q11EdgeS003G006082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_734ec92d031be284 : q11EdgeS003G006082P06AtanH4 = N3.frac (13216177482654471421582367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanH4_exact : hsum (-q11EdgeS003G006082P06AtanDown ^ 2) 4 2 = q11EdgeS003G006082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge8 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (-9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P06AtanH4 = N3.frac (13216177482654471421582367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_734ec92d031be284
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9111837011827722242841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9111837011827722242841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH5) = N3.frac (-9111837011827722242841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9111837011827722242841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13216177482654471421582367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH5)) = N3.frac (13216177482654471421582367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13216177482654471421582367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13216177482654471421582367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH5)) = q11EdgeS003G006082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P06AtanDown ^ 2) 4 1 q11EdgeS003G006082P06AtanH5 q11EdgeS003G006082P06AtanH4 q11EdgeS003G006082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6a0341330a4923ff : q11EdgeS003G006082P06AtanH3 = N3.frac (15982855167752226985680443789443084136185790962455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanH3_exact : hsum (-q11EdgeS003G006082P06AtanDown ^ 2) 3 3 = q11EdgeS003G006082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge8 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (-9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P06AtanH3 = N3.frac (15982855167752226985680443789443084136185790962455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a0341330a4923ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P06AtanH4 = N3.frac (13216177482654471421582367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_734ec92d031be284
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9111837011827722242841 : Int) * (13216177482654471421582367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13380406126815016365727052919432725718495287183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH4) = N3.frac (-13380406126815016365727052919432725718495287183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13380406126815016365727052919432725718495287183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15982855167752226985680443789443084136185790962455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH4)) = N3.frac (15982855167752226985680443789443084136185790962455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15982855167752226985680443789443084136185790962455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15982855167752226985680443789443084136185790962455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH4)) = q11EdgeS003G006082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P06AtanDown ^ 2) 3 2 q11EdgeS003G006082P06AtanH4 q11EdgeS003G006082P06AtanH3 q11EdgeS003G006082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_25b28e41b6bc9c67 : q11EdgeS003G006082P06AtanH2 = N3.frac (135319058131574559776652653680421163084546286493305026023341058296414049477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanH2_exact : hsum (-q11EdgeS003G006082P06AtanDown ^ 2) 2 4 = q11EdgeS003G006082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge8 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (-9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P06AtanH2 = N3.frac (135319058131574559776652653680421163084546286493305026023341058296414049477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_25b28e41b6bc9c67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P06AtanH3 = N3.frac (15982855167752226985680443789443084136185790962455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a0341330a4923ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9111837011827722242841 : Int) * (15982855167752226985680443789443084136185790962455 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-145633171272206720252250775356712526833994713223526750404523840623534655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH3) = N3.frac (-145633171272206720252250775356712526833994713223526750404523840623534655) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-145633171272206720252250775356712526833994713223526750404523840623534655 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135319058131574559776652653680421163084546286493305026023341058296414049477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH3)) = N3.frac (135319058131574559776652653680421163084546286493305026023341058296414049477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135319058131574559776652653680421163084546286493305026023341058296414049477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135319058131574559776652653680421163084546286493305026023341058296414049477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH3)) = q11EdgeS003G006082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P06AtanDown ^ 2) 2 3 q11EdgeS003G006082P06AtanH3 q11EdgeS003G006082P06AtanH2 q11EdgeS003G006082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_72d93b1ec2328f55 : q11EdgeS003G006082P06AtanH1 = N3.frac (818655993222683537194759154584296238886861615866000930552226278853758738795763699276237346721449289) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanH1_exact : hsum (-q11EdgeS003G006082P06AtanDown ^ 2) 1 5 = q11EdgeS003G006082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge8 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (-9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P06AtanH1 = N3.frac (818655993222683537194759154584296238886861615866000930552226278853758738795763699276237346721449289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_72d93b1ec2328f55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P06AtanH2 = N3.frac (135319058131574559776652653680421163084546286493305026023341058296414049477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_25b28e41b6bc9c67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9111837011827722242841 : Int) * (135319058131574559776652653680421163084546286493305026023341058296414049477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1233005202288948175774734096993775078393208413770128625794913385931951876594304160867685583044157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH2) = N3.frac (-1233005202288948175774734096993775078393208413770128625794913385931951876594304160867685583044157) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1233005202288948175774734096993775078393208413770128625794913385931951876594304160867685583044157 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818655993222683537194759154584296238886861615866000930552226278853758738795763699276237346721449289 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH2)) = N3.frac (818655993222683537194759154584296238886861615866000930552226278853758738795763699276237346721449289) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818655993222683537194759154584296238886861615866000930552226278853758738795763699276237346721449289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818655993222683537194759154584296238886861615866000930552226278853758738795763699276237346721449289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH2)) = q11EdgeS003G006082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P06AtanDown ^ 2) 1 4 q11EdgeS003G006082P06AtanH2 q11EdgeS003G006082P06AtanH1 q11EdgeS003G006082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b935ad55e93869a : q11EdgeS003G006082P06AtanH0 = N3.frac (991679716403792796086269845323514280256356485631607023801971047015862478693536361959415252220429291981451534495316743353077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanH0_exact : hsum (-q11EdgeS003G006082P06AtanDown ^ 2) 0 6 = q11EdgeS003G006082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge8 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (-9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P06AtanH0 = N3.frac (991679716403792796086269845323514280256356485631607023801971047015862478693536361959415252220429291981451534495316743353077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b935ad55e93869a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P06AtanH1 = N3.frac (818655993222683537194759154584296238886861615866000930552226278853758738795763699276237346721449289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_72d93b1ec2328f55
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9111837011827722242841 : Int) * (818655993222683537194759154584296238886861615866000930552226278853758738795763699276237346721449289 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2486486659667010931259035897645291360580244607644028637832805252286855782947497972998208792423773121371186714191041596683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH1) = N3.frac (-2486486659667010931259035897645291360580244607644028637832805252286855782947497972998208792423773121371186714191041596683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2486486659667010931259035897645291360580244607644028637832805252286855782947497972998208792423773121371186714191041596683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991679716403792796086269845323514280256356485631607023801971047015862478693536361959415252220429291981451534495316743353077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH1)) = N3.frac (991679716403792796086269845323514280256356485631607023801971047015862478693536361959415252220429291981451534495316743353077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991679716403792796086269845323514280256356485631607023801971047015862478693536361959415252220429291981451534495316743353077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991679716403792796086269845323514280256356485631607023801971047015862478693536361959415252220429291981451534495316743353077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P06AtanDown ^ 2)) * q11EdgeS003G006082P06AtanH1)) = q11EdgeS003G006082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P06AtanDown ^ 2) 0 5 q11EdgeS003G006082P06AtanH1 q11EdgeS003G006082P06AtanH0 q11EdgeS003G006082P06AtanH1_exact hBridge33
theorem q11EdgeS003G006082P06AtanP0_exact : (q11EdgeS003G006082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G006082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6455bc2f55706ee0 : q11EdgeS003G006082P06AtanP1 = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanP1_exact : (q11EdgeS003G006082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G006082P06AtanP1 = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6455bc2f55706ee0
  have hBridge2 : q11EdgeS003G006082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge10 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9111837011827722242841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P06AtanP0 * (q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9111837011827722242841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9111837011827722242841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P06AtanP0 * (q11EdgeS003G006082P06AtanDown ^ 2)) = q11EdgeS003G006082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06AtanDown ^ 2) 0 q11EdgeS003G006082P06AtanP0 q11EdgeS003G006082P06AtanP1 q11EdgeS003G006082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ddc5eab114bf2f1a : q11EdgeS003G006082P06AtanP2 = N3.frac (83025573730113554455978231287795735375751281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanP2_exact : (q11EdgeS003G006082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G006082P06AtanP2 = N3.frac (83025573730113554455978231287795735375751281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ddc5eab114bf2f1a
  have hBridge2 : q11EdgeS003G006082P06AtanP1 = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6455bc2f55706ee0
  have hBridge3 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge10 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9111837011827722242841 : Int) * (9111837011827722242841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (83025573730113554455978231287795735375751281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P06AtanP1 * (q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (83025573730113554455978231287795735375751281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83025573730113554455978231287795735375751281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (83025573730113554455978231287795735375751281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P06AtanP1 * (q11EdgeS003G006082P06AtanDown ^ 2)) = q11EdgeS003G006082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06AtanDown ^ 2) 1 q11EdgeS003G006082P06AtanP1 q11EdgeS003G006082P06AtanP2 q11EdgeS003G006082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e936fa3aa92a3b3e : q11EdgeS003G006082P06AtanP3 = N3.frac (756515495642280124825796819774372265406939039982752867194698829321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanP3_exact : (q11EdgeS003G006082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G006082P06AtanP3 = N3.frac (756515495642280124825796819774372265406939039982752867194698829321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e936fa3aa92a3b3e
  have hBridge2 : q11EdgeS003G006082P06AtanP2 = N3.frac (83025573730113554455978231287795735375751281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ddc5eab114bf2f1a
  have hBridge3 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge10 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83025573730113554455978231287795735375751281 : Int) * (9111837011827722242841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (756515495642280124825796819774372265406939039982752867194698829321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P06AtanP2 * (q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (756515495642280124825796819774372265406939039982752867194698829321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (756515495642280124825796819774372265406939039982752867194698829321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (756515495642280124825796819774372265406939039982752867194698829321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P06AtanP2 * (q11EdgeS003G006082P06AtanDown ^ 2)) = q11EdgeS003G006082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06AtanDown ^ 2) 2 q11EdgeS003G006082P06AtanP2 q11EdgeS003G006082P06AtanP3 q11EdgeS003G006082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e33003abdd29c55b : q11EdgeS003G006082P06AtanP4 = N3.frac (6893245893214521960614394256734227865305470591831154076710112113197279326362095173140961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanP4_exact : (q11EdgeS003G006082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G006082P06AtanP4 = N3.frac (6893245893214521960614394256734227865305470591831154076710112113197279326362095173140961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e33003abdd29c55b
  have hBridge2 : q11EdgeS003G006082P06AtanP3 = N3.frac (756515495642280124825796819774372265406939039982752867194698829321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e936fa3aa92a3b3e
  have hBridge3 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge10 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (756515495642280124825796819774372265406939039982752867194698829321 : Int) * (9111837011827722242841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6893245893214521960614394256734227865305470591831154076710112113197279326362095173140961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P06AtanP3 * (q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (6893245893214521960614394256734227865305470591831154076710112113197279326362095173140961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6893245893214521960614394256734227865305470591831154076710112113197279326362095173140961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6893245893214521960614394256734227865305470591831154076710112113197279326362095173140961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P06AtanP3 * (q11EdgeS003G006082P06AtanDown ^ 2)) = q11EdgeS003G006082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06AtanDown ^ 2) 3 q11EdgeS003G006082P06AtanP3 q11EdgeS003G006082P06AtanP4 q11EdgeS003G006082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9e5556343dc604f : q11EdgeS003G006082P06AtanP5 = N3.frac (62810133061421527914584558388248168534130594016142187746868183176542325871371500905645856593907707461566110201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanP5_exact : (q11EdgeS003G006082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G006082P06AtanP5 = N3.frac (62810133061421527914584558388248168534130594016142187746868183176542325871371500905645856593907707461566110201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9e5556343dc604f
  have hBridge2 : q11EdgeS003G006082P06AtanP4 = N3.frac (6893245893214521960614394256734227865305470591831154076710112113197279326362095173140961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e33003abdd29c55b
  have hBridge3 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge10 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6893245893214521960614394256734227865305470591831154076710112113197279326362095173140961 : Int) * (9111837011827722242841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (62810133061421527914584558388248168534130594016142187746868183176542325871371500905645856593907707461566110201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P06AtanP4 * (q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (62810133061421527914584558388248168534130594016142187746868183176542325871371500905645856593907707461566110201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62810133061421527914584558388248168534130594016142187746868183176542325871371500905645856593907707461566110201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (62810133061421527914584558388248168534130594016142187746868183176542325871371500905645856593907707461566110201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P06AtanP4 * (q11EdgeS003G006082P06AtanDown ^ 2)) = q11EdgeS003G006082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06AtanDown ^ 2) 4 q11EdgeS003G006082P06AtanP4 q11EdgeS003G006082P06AtanP5 q11EdgeS003G006082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d32c9ad228dab02e : q11EdgeS003G006082P06AtanP6 = N3.frac (572315695146884758535022698508311189646123057379680656287461036206544152835256105112302253373516297106026879509420460752967889321041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanP6_exact : (q11EdgeS003G006082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G006082P06AtanP6 = N3.frac (572315695146884758535022698508311189646123057379680656287461036206544152835256105112302253373516297106026879509420460752967889321041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d32c9ad228dab02e
  have hBridge2 : q11EdgeS003G006082P06AtanP5 = N3.frac (62810133061421527914584558388248168534130594016142187746868183176542325871371500905645856593907707461566110201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9e5556343dc604f
  have hBridge3 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95455942779 : Int) * (-95455942779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9111837011827722242841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P06AtanDown ^ 2) = (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanDown) := pow_two q11EdgeS003G006082P06AtanDown
  have hBridge10 : (q11EdgeS003G006082P06AtanDown ^ 2) = N3.frac (9111837011827722242841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62810133061421527914584558388248168534130594016142187746868183176542325871371500905645856593907707461566110201 : Int) * (9111837011827722242841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (572315695146884758535022698508311189646123057379680656287461036206544152835256105112302253373516297106026879509420460752967889321041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P06AtanP5 * (q11EdgeS003G006082P06AtanDown ^ 2)) = N3.frac (572315695146884758535022698508311189646123057379680656287461036206544152835256105112302253373516297106026879509420460752967889321041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (572315695146884758535022698508311189646123057379680656287461036206544152835256105112302253373516297106026879509420460752967889321041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (572315695146884758535022698508311189646123057379680656287461036206544152835256105112302253373516297106026879509420460752967889321041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P06AtanP5 * (q11EdgeS003G006082P06AtanDown ^ 2)) = q11EdgeS003G006082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P06AtanDown ^ 2) 5 q11EdgeS003G006082P06AtanP5 q11EdgeS003G006082P06AtanP6 q11EdgeS003G006082P06AtanP5_exact hBridge19
def q11EdgeS003G006082P06AtanSeries : QI := ⟨((-1487707002265950546825980403369796628238033838587744726625720368732673157230269167518678830038140981299031823120990666393547430890546591029609715138579011744619 : Rat) / (5005 * 2 ^ 520)), ((-1487707002250284129512278314479308397806815309075860407902017379078212097480963742542959551096653623296583474954180388417152795624293196830399837925581360450709 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G006082P06AtanShifted : QI := ⟨((259477587094845038713728181315181957386184050294619523316614490552102492995785700489151553142723885281737028343193931785131417930047932021603519194372885828633930860139427461 : Rat) / (477313995361328125 * 2 ^ 520)), ((259477587096339104699222833222095898965497609160289411982398993852929357555276353964812155957817176234736311100792890565806924837012020069936274546673170509590955721627486587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G006082P06AtanPositive : QI := ⟨((2314008299399271665297773680985170596248883814609924650005132375777361437354134940769477393786614751708227780676746342146440765769624879419741922339839601061907368693055403653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2314008299400765731291459992888344632857905380691905605549339025798411071549307530893798571427210740734822446840390876080386366603618186545775243876645963938980348194835876219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G006082P06AtanValue : QI := ⟨((1552969137587 : Rat) / 1099511627776), ((1552969137589 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_83678dc78c8ce027 : q11EdgeS003G006082P06AtanSeries.lo = N3.frac (-1487707002265950546825980403369796628238033838587744726625720368732673157230269167518678830038140981299031823120990666393547430890546591029609715138579011744619) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c166b5032b39432 : q11EdgeS003G006082P06AtanSeries.hi = N3.frac (-1487707002250284129512278314479308397806815309075860407902017379078212097480963742542959551096653623296583474954180388417152795624293196830399837925581360450709) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanSeries_exact : atser q11EdgeS003G006082P06AtanRatio = q11EdgeS003G006082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082P06AtanRatio q11EdgeS003G006082P06AtanDown q11EdgeS003G006082P06AtanUp q11EdgeS003G006082P06AtanH0 q11EdgeS003G006082P06AtanP6 q11EdgeS003G006082P06AtanSeries
    q11EdgeS003G006082P06AtanDown_exact q11EdgeS003G006082P06AtanUp_exact q11EdgeS003G006082P06AtanH0_exact q11EdgeS003G006082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P06AtanDown = N3.frac (-95455942779) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082P06AtanUp = N3.frac (-47727971389) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G006082P06AtanH0 = N3.frac (991679716403792796086269845323514280256356485631607023801971047015862478693536361959415252220429291981451534495316743353077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b935ad55e93869a
  have hBridge7 : q11EdgeS003G006082P06AtanP6 = N3.frac (572315695146884758535022698508311189646123057379680656287461036206544152835256105112302253373516297106026879509420460752967889321041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d32c9ad228dab02e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-95455942779 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95455942778 rfl
  have hBridge11 : q11EdgeS003G006082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-95455942779 : Int) * (991679716403792796086269845323514280256356485631607023801971047015862478693536361959415252220429291981451534495316743353077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-94661722264135392801783389502754559879340134143476215737855439291360887471503313644353774636253151190196921206146699696991946705580983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanH0) = N3.frac (-94661722264135392801783389502754559879340134143476215737855439291360887471503313644353774636253151190196921206146699696991946705580983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G006082P06AtanDown) = N3.frac (95455942779) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-95455942779) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (95455942779 : Int) * (572315695146884758535022698508311189646123057379680656287461036206544152835256105112302253373516297106026879509420460752967889321041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (54630934247464639510826358576275521574785739824427330403869047247323925878379237383410333266975131370576865106487167093087118097453694856712939 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G006082P06AtanDown) * q11EdgeS003G006082P06AtanP6) = N3.frac (54630934247464639510826358576275521574785739824427330403869047247323925878379237383410333266975131370576865106487167093087118097453694856712939) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (54630934247464639510826358576275521574785739824427330403869047247323925878379237383410333266975131370576865106487167093087118097453694856712939 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (54630934247464639510826358576275521574785739824427330403869047247323925878379237383410333266975131370576865106487167093087118097453694856712939 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G006082P06AtanDown) * q11EdgeS003G006082P06AtanP6) / (13 : Rat)) = N3.frac (54630934247464639510826358576275521574785739824427330403869047247323925878379237383410333266975131370576865106487167093087118097453694856712939) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-94661722264135392801783389502754559879340134143476215737855439291360887471503313644353774636253151190196921206146699696991946705580983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (54630934247464639510826358576275521574785739824427330403869047247323925878379237383410333266975131370576865106487167093087118097453694856712939 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1487707002265950546825980403369796628238033838587744726625720368732673157230269167518678830038140981299031823120990666393547430890546591029609715138579011744619 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanH0) - (((-q11EdgeS003G006082P06AtanDown) * q11EdgeS003G006082P06AtanP6) / (13 : Rat))) = N3.frac (-1487707002265950546825980403369796628238033838587744726625720368732673157230269167518678830038140981299031823120990666393547430890546591029609715138579011744619) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-94661722264135392801783389502754559879340134143476215737855439291360887471503313644353774636253151190196921206146699696991946705580983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (54630934247464639510826358576275521574785739824427330403869047247323925878379237383410333266975131370576865106487167093087118097453694856712939 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1487707002265908481006609855597373291941930106436132141606055559688262178063888728095752478025355755342416252269835322207415435771884913948674675793539342781589 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanH0) + (((-q11EdgeS003G006082P06AtanDown) * q11EdgeS003G006082P06AtanP6) / (13 : Rat))) = N3.frac (-1487707002265908481006609855597373291941930106436132141606055559688262178063888728095752478025355755342416252269835322207415435771884913948674675793539342781589) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-47727971389 : Int) * 1099511627776 - (-95455942779 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G006082P06AtanUp - q11EdgeS003G006082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1487707002265908481006609855597373291941930106436132141606055559688262178063888728095752478025355755342416252269835322207415435771884913948674675793539342781589 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1487707002250284129512278314479308397806815309075860407902017379078212097480963742542959551096653623296583474954180388417152795624293196830399837925581360450709 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanH0) + (((-q11EdgeS003G006082P06AtanDown) * q11EdgeS003G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P06AtanUp - q11EdgeS003G006082P06AtanDown)) = N3.frac (-1487707002250284129512278314479308397806815309075860407902017379078212097480963742542959551096653623296583474954180388417152795624293196830399837925581360450709) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G006082P06AtanSeries.lo = N3.frac (-1487707002265950546825980403369796628238033838587744726625720368732673157230269167518678830038140981299031823120990666393547430890546591029609715138579011744619) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83678dc78c8ce027
  have hBridge53 : q11EdgeS003G006082P06AtanSeries.hi = N3.frac (-1487707002250284129512278314479308397806815309075860407902017379078212097480963742542959551096653623296583474954180388417152795624293196830399837925581360450709) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c166b5032b39432
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1487707002265950546825980403369796628238033838587744726625720368732673157230269167518678830038140981299031823120990666393547430890546591029609715138579011744619 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1487707002265950546825980403369796628238033838587744726625720368732673157230269167518678830038140981299031823120990666393547430890546591029609715138579011744619 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanH0) - (((-q11EdgeS003G006082P06AtanDown) * q11EdgeS003G006082P06AtanP6) / (13 : Rat))) = q11EdgeS003G006082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1487707002250284129512278314479308397806815309075860407902017379078212097480963742542959551096653623296583474954180388417152795624293196830399837925581360450709 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1487707002250284129512278314479308397806815309075860407902017379078212097480963742542959551096653623296583474954180388417152795624293196830399837925581360450709 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G006082P06AtanDown * q11EdgeS003G006082P06AtanH0) + (((-q11EdgeS003G006082P06AtanDown) * q11EdgeS003G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P06AtanUp - q11EdgeS003G006082P06AtanDown)) = q11EdgeS003G006082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9ba27a1dc997e8fc : q11EdgeS003G006082P06AtanShifted.lo = N3.frac (259477587094845038713728181315181957386184050294619523316614490552102492995785700489151553142723885281737028343193931785131417930047932021603519194372885828633930860139427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5512eb04b0ba01ec : q11EdgeS003G006082P06AtanShifted.hi = N3.frac (259477587096339104699222833222095898965497609160289411982398993852929357555276353964812155957817176234736311100792890565806924837012020069936274546673170509590955721627486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanShifted_exact : atanS q11EdgeS003G006082P06AtanReduced = q11EdgeS003G006082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082P06AtanReduced q11EdgeS003G006082P06AtanRatio q11EdgeS003G006082P06AtanIndex q11EdgeS003G006082P06AtanSeries q11EdgeS003G006082P06AtanShifted
    q11EdgeS003G006082P06AtanIndex_exact q11EdgeS003G006082P06AtanRatio_exact q11EdgeS003G006082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G006082P06AtanSeries.lo = N3.frac (-1487707002265950546825980403369796628238033838587744726625720368732673157230269167518678830038140981299031823120990666393547430890546591029609715138579011744619) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83678dc78c8ce027
  have hBridge9 : q11EdgeS003G006082P06AtanSeries.hi = N3.frac (-1487707002250284129512278314479308397806815309075860407902017379078212097480963742542959551096653623296583474954180388417152795624293196830399837925581360450709) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c166b5032b39432
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1487707002265950546825980403369796628238033838587744726625720368732673157230269167518678830038140981299031823120990666393547430890546591029609715138579011744619 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (259477587094845038713728181315181957386184050294619523316614490552102492995785700489151553142723885281737028343193931785131417930047932021603519194372885828633930860139427461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G006082P06AtanSeries.lo) = N3.frac (259477587094845038713728181315181957386184050294619523316614490552102492995785700489151553142723885281737028343193931785131417930047932021603519194372885828633930860139427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1487707002250284129512278314479308397806815309075860407902017379078212097480963742542959551096653623296583474954180388417152795624293196830399837925581360450709 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (259477587096339104699222833222095898965497609160289411982398993852929357555276353964812155957817176234736311100792890565806924837012020069936274546673170509590955721627486587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G006082P06AtanSeries.hi) = N3.frac (259477587096339104699222833222095898965497609160289411982398993852929357555276353964812155957817176234736311100792890565806924837012020069936274546673170509590955721627486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G006082P06AtanShifted.lo = N3.frac (259477587094845038713728181315181957386184050294619523316614490552102492995785700489151553142723885281737028343193931785131417930047932021603519194372885828633930860139427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ba27a1dc997e8fc
  have hBridge21 : q11EdgeS003G006082P06AtanShifted.hi = N3.frac (259477587096339104699222833222095898965497609160289411982398993852929357555276353964812155957817176234736311100792890565806924837012020069936274546673170509590955721627486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5512eb04b0ba01ec
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (259477587094845038713728181315181957386184050294619523316614490552102492995785700489151553142723885281737028343193931785131417930047932021603519194372885828633930860139427461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (259477587094845038713728181315181957386184050294619523316614490552102492995785700489151553142723885281737028343193931785131417930047932021603519194372885828633930860139427461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G006082P06AtanSeries.lo) = q11EdgeS003G006082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (259477587096339104699222833222095898965497609160289411982398993852929357555276353964812155957817176234736311100792890565806924837012020069936274546673170509590955721627486587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (259477587096339104699222833222095898965497609160289411982398993852929357555276353964812155957817176234736311100792890565806924837012020069936274546673170509590955721627486587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G006082P06AtanSeries.hi) = q11EdgeS003G006082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G006082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2457f4a4fcab4913 : q11EdgeS003G006082P06AtanPositive.lo = N3.frac (2314008299399271665297773680985170596248883814609924650005132375777361437354134940769477393786614751708227780676746342146440765769624879419741922339839601061907368693055403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1b84b71969a546c : q11EdgeS003G006082P06AtanPositive.hi = N3.frac (2314008299400765731291459992888344632857905380691905605549339025798411071549307530893798571427210740734822446840390876080386366603618186545775243876645963938980348194835876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P06AtanPositive_exact : atanP q11EdgeS003G006082P06AtanMagnitude = q11EdgeS003G006082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082P06AtanMagnitude q11EdgeS003G006082P06AtanReduced q11EdgeS003G006082P06AtanShifted q11EdgeS003G006082P06AtanPositive
    q11EdgeS003G006082P06AtanReduced_exact q11EdgeS003G006082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P06AtanMagnitude = N3.frac (6977520159959381401929) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (1 : Int) * 1114427229050000000000 < (6977520159959381401929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5863092930909381401928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082P06AtanShifted.lo = N3.frac (259477587094845038713728181315181957386184050294619523316614490552102492995785700489151553142723885281737028343193931785131417930047932021603519194372885828633930860139427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ba27a1dc997e8fc
  have hBridge24 : q11EdgeS003G006082P06AtanShifted.hi = N3.frac (259477587096339104699222833222095898965497609160289411982398993852929357555276353964812155957817176234736311100792890565806924837012020069936274546673170509590955721627486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5512eb04b0ba01ec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (259477587096339104699222833222095898965497609160289411982398993852929357555276353964812155957817176234736311100792890565806924837012020069936274546673170509590955721627486587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2314008299399271665297773680985170596248883814609924650005132375777361437354134940769477393786614751708227780676746342146440765769624879419741922339839601061907368693055403653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P06AtanShifted.hi) = N3.frac (2314008299399271665297773680985170596248883814609924650005132375777361437354134940769477393786614751708227780676746342146440765769624879419741922339839601061907368693055403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (259477587094845038713728181315181957386184050294619523316614490552102492995785700489151553142723885281737028343193931785131417930047932021603519194372885828633930860139427461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2314008299400765731291459992888344632857905380691905605549339025798411071549307530893798571427210740734822446840390876080386366603618186545775243876645963938980348194835876219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P06AtanShifted.lo) = N3.frac (2314008299400765731291459992888344632857905380691905605549339025798411071549307530893798571427210740734822446840390876080386366603618186545775243876645963938980348194835876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082P06AtanPositive.lo = N3.frac (2314008299399271665297773680985170596248883814609924650005132375777361437354134940769477393786614751708227780676746342146440765769624879419741922339839601061907368693055403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2457f4a4fcab4913
  have hBridge46 : q11EdgeS003G006082P06AtanPositive.hi = N3.frac (2314008299400765731291459992888344632857905380691905605549339025798411071549307530893798571427210740734822446840390876080386366603618186545775243876645963938980348194835876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1b84b71969a546c
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2314008299399271665297773680985170596248883814609924650005132375777361437354134940769477393786614751708227780676746342146440765769624879419741922339839601061907368693055403653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2314008299399271665297773680985170596248883814609924650005132375777361437354134940769477393786614751708227780676746342146440765769624879419741922339839601061907368693055403653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P06AtanShifted.hi) = q11EdgeS003G006082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2314008299400765731291459992888344632857905380691905605549339025798411071549307530893798571427210740734822446840390876080386366603618186545775243876645963938980348194835876219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2314008299400765731291459992888344632857905380691905605549339025798411071549307530893798571427210740734822446840390876080386366603618186545775243876645963938980348194835876219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P06AtanShifted.lo) = q11EdgeS003G006082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082P06AtanValue_exact : atanI q11EdgeS003G006082P06AtanArgument = q11EdgeS003G006082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082P06AtanArgument q11EdgeS003G006082P06AtanMagnitude q11EdgeS003G006082P06AtanPositive q11EdgeS003G006082P06AtanValue
    q11EdgeS003G006082P06AtanMagnitude_exact q11EdgeS003G006082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P06AtanArgument = N3.frac (6977520159959381401929) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (0 : Int) * 1114427229050000000000 ≤ (6977520159959381401929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6977520159959381401929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P06AtanPositive.lo = N3.frac (2314008299399271665297773680985170596248883814609924650005132375777361437354134940769477393786614751708227780676746342146440765769624879419741922339839601061907368693055403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2457f4a4fcab4913
  have hBridge10 : q11EdgeS003G006082P06AtanPositive.hi = N3.frac (2314008299400765731291459992888344632857905380691905605549339025798411071549307530893798571427210740734822446840390876080386366603618186545775243876645963938980348194835876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1b84b71969a546c
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1552969137587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2314008299399271665297773680985170596248883814609924650005132375777361437354134940769477393786614751708227780676746342146440765769624879419741922339839601061907368693055403653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 73266934727569500262243657238448339751435682740717264448406265814351071191670324913436493076981996662797515539758021320317031352417224480398135194635243030328577462766665728 rfl
  have hInt13 : (2314008299399271665297773680985170596248883814609924650005132375777361437354134940769477393786614751708227780676746342146440765769624879419741922339839601061907368693055403653 : Int) * 1099511627776 < ((1552969137587 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1565065064524449505679357786023765035932993661303836662687981063917763893908869289805640188132133033991221269866085794219796205548798414742792792863847444969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G006082P06AtanPositive.lo) = N3.frac (1552969137587) 1099511627776 := root129_rdn_cert (1552969137587 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1552969137589 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2314008299400765731291459992888344632857905380691905605549339025798411071549307530893798571427210740734822446840390876080386366603618186545775243876645963938980348194835876219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77677868198354233709571706982152373554637431738709028480246894105802354941570944835310805275602113756889428491310640998528066885599334207169150620802837379257458715938258943 rfl
  have hInt17 : (2314008299400765731291459992888344632857905380691905605549339025798411071549307530893798571427210740734822446840390876080386366603618186545775243876645963938980348194835876219 : Int) * 1099511627776 ≤ (1552969137589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1560654131053664772232029736280061002129791912305844898656140435626312610158968669883765875933512916897129356914533174541585170015616305016021777437679850620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G006082P06AtanPositive.hi) = N3.frac (1552969137589) 1099511627776 := root129_rup_cert (1552969137589 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082P06AtanValue.lo = N3.frac (1552969137587) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G006082P06AtanValue.hi = N3.frac (1552969137589) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1552969137587 : Int) * 1099511627776 = (1552969137587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082P06AtanPositive.lo) = q11EdgeS003G006082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1552969137589 : Int) * 1099511627776 = (1552969137589 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082P06AtanPositive.hi) = q11EdgeS003G006082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082P06 : EV := ⟨⟨((-665735450443 : Rat) / 1099511627776), ((-83216931305 : Rat) / 137438953472)⟩, ⟨((739799592973 : Rat) / 2199023255552), ((46237474561 : Rat) / 137438953472)⟩, ⟨((1552969137587 : Rat) / 1099511627776), ((1552969137589 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G006082P06AtU_exact : edge q11EdgeS003G006082P06U q11EdgeS003G006082Y = q11EdgeS003G006082P06 := by
  refine q11Edge082_exact q11EdgeS003G006082P06U q11EdgeS003G006082Y q11EdgeS003G006082P06LogArgument q11EdgeS003G006082P06AtanArgument q11EdgeS003G006082P06LogValue q11EdgeS003G006082P06AtanValue q11EdgeS003G006082P06
    q11EdgeS003G006082P06LogArgument_exact q11EdgeS003G006082P06AtanArgument_exact q11EdgeS003G006082P06LogValue_exact q11EdgeS003G006082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P06U = N3.frac (6977520159959381401929) (5047365536463761605000) := rfl
  have hBridge5 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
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
  have hInt17 : 0 < (5047365536463761605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5047365536463761604999 rfl
  have hInt18 : (0 : Int) * 5047365536463761605000 ≤ (6977520159959381401929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6977520159959381401929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082P06LogValue.lo = N3.frac (739799592973) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G006082P06LogValue.hi = N3.frac (46237474561) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (739799592973 : Int) * (2199023255552 : Int) = (739799592973 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.lo) = N3.frac (739799592973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (46237474561 : Int) * (137438953472 : Int) = (46237474561 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.hi) = N3.frac (46237474561) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082P06AtanValue.lo = N3.frac (1552969137587) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G006082P06AtanValue.hi = N3.frac (1552969137589) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((739799592973 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1459223662579 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1459223662579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6977520159959381401929 : Int) * (-1459223662579 : Int) * (11099274193955508010299120680960000 : Int) = (-10181762523534738473194011075714891 : Int) * 5047365536463761605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10181762523534738473194011075714891) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (1552969137587 : Int) * (8671307964027740633046188032 : Int) = (2704173582501950958284921875 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082P06AtanValue.lo) = N3.frac (2704173582501950958284921875) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10181762523534738473194011075714891 : Int) * 8671307964027740633046188032 + (2704173582501950958284921875 : Int) * 11099274193955508010299120680960000) * (11099274193955508010299120680960000 : Int) = (-6720420337932241246589311075714891 : Int) * 11099274193955508010299120680960000 * 8671307964027740633046188032 := rfl
  have hBridge57 : ((q11EdgeS003G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P06AtanValue.lo)) = N3.frac (-6720420337932241246589311075714891) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((46237474561 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-91201478911 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.hi) - (1 : Rat)) = N3.frac (-91201478911) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (693704637122219250643695042560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6977520159959381401929 : Int) * (-91201478911 : Int) * (693704637122219250643695042560000 : Int) = (-636360157719612869544633308219319 : Int) * 5047365536463761605000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.hi) - (1 : Rat))) = N3.frac (-636360157719612869544633308219319) (693704637122219250643695042560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (1552969137589 : Int) * (8671307964027740633046188032 : Int) = (2704173582505433543375703125 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082P06AtanValue.hi) = N3.frac (2704173582505433543375703125) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (693704637122219250643695042560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (693704637122219250643695042560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636360157719612869544633308219319 : Int) * 8671307964027740633046188032 + (2704173582505433543375703125 : Int) * 693704637122219250643695042560000) * (693704637122219250643695042560000 : Int) = (-420026271119178186074577058219319 : Int) * 693704637122219250643695042560000 * 8671307964027740633046188032 := rfl
  have hBridge77 : ((q11EdgeS003G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P06AtanValue.hi)) = N3.frac (-420026271119178186074577058219319) (693704637122219250643695042560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11099274193955508010299120680960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-665735450443 : Int) * 11099274193955508010299120680960000 ≤ (-6720420337932241246589311075714891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4521302108038960684017107372867584 rfl
  have hInt80 : (-6720420337932241246589311075714891 : Int) * 1099511627776 < ((-665735450443 : Int)+1) * 11099274193955508010299120680960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6577972085916547326282013308092415 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P06AtanValue.lo))) = N3.frac (-665735450443) 1099511627776 := root129_rdn_cert (-665735450443 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (693704637122219250643695042560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-665735450440 : Int)-1) * 693704637122219250643695042560000 < (-420026271119178186074577058219319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639978134592561341851312068755455 rfl
  have hInt84 : (-420026271119178186074577058219319 : Int) * 1099511627776 ≤ (-665735450440 : Int) * 693704637122219250643695042560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53726502529657908792382973804544 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P06AtanValue.hi))) = N3.frac (-665735450440) 1099511627776 := root129_rup_cert (-665735450440 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082P06.g.lo = N3.frac (-665735450443) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-665735450443 : Int) * 1099511627776 = (-665735450443 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P06AtanValue.lo))) = q11EdgeS003G006082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082P06.g.hi = N3.frac (-83216931305) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-665735450440 : Int) * 137438953472 = (-83216931305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P06AtanValue.hi))) = q11EdgeS003G006082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082P06.l.lo = N3.frac (739799592973) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (739799592973 : Int) * 2199023255552 = (739799592973 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.lo) = q11EdgeS003G006082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082P06.l.hi = N3.frac (46237474561) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (46237474561 : Int) * 137438953472 = (46237474561 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P06LogValue.hi) = q11EdgeS003G006082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082P06.a.lo = N3.frac (1552969137587) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1552969137587 : Int) * 1099511627776 = (1552969137587 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G006082P06AtanValue.lo = q11EdgeS003G006082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082P06.a.hi = N3.frac (1552969137589) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1552969137589 : Int) * 1099511627776 = (1552969137589 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G006082P06AtanValue.hi = q11EdgeS003G006082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082P06_exact : edge (q11EdgeS003G006082X - pinnedEdge 6) q11EdgeS003G006082Y = q11EdgeS003G006082P06 := by
  rw [q11EdgeS003G006082P06U_exact]
  exact q11EdgeS003G006082P06AtU_exact

end Li2Lean.P0.Q11Data
end
