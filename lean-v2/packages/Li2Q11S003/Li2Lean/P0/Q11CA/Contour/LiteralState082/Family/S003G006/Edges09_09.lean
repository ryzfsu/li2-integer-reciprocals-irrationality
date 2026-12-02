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
def q11EdgeS003G006082F00U : Rat := ((14548568464655023809429 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082F00LogArgument : Rat := ((212902792419602697934387346685030878909306041 : Rat) / 25475898858682115980209165386272176025000000)
def q11EdgeS003G006082F00AtanArgument : Rat := ((14548568464655023809429 : Rat) / 1114427229050000000000)
theorem q11EdgeS003G006082F00U_exact : q11EdgeS003G006082X + frequencyEdge 0 = q11EdgeS003G006082F00U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 2 + (1 : Int) * 5047365536463761605000) * (5047365536463761605000 : Int) = (14548568464655023809429 : Int) * 5047365536463761605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G006082X + frequencyEdge 0) = N3.frac (14548568464655023809429) (5047365536463761605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082F00U = N3.frac (14548568464655023809429) (5047365536463761605000) := rfl
  have hInt9 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14548568464655023809429 : Int) * 5047365536463761605000 = (14548568464655023809429 : Int) * 5047365536463761605000 := rfl
  have hBridge12 : (q11EdgeS003G006082X + frequencyEdge 0) = q11EdgeS003G006082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082F00LogArgument_exact : q11EdgeS003G006082F00U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082F00LogArgument := by
  have hBridge1 : q11EdgeS003G006082F00U = N3.frac (14548568464655023809429) (5047365536463761605000) := rfl
  have hInt2 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14548568464655023809429 : Int) * (14548568464655023809429 : Int) * (25475898858682115980209165386272176025000000 : Int) = (211660844370754636770484846685030878909306041 : Int) * 5047365536463761605000 * 5047365536463761605000 := rfl
  have hBridge6 : (q11EdgeS003G006082F00U * q11EdgeS003G006082F00U) = N3.frac (211660844370754636770484846685030878909306041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00U ^ 2) = (q11EdgeS003G006082F00U * q11EdgeS003G006082F00U) := pow_two q11EdgeS003G006082F00U
  have hBridge8 : (q11EdgeS003G006082F00U ^ 2) = N3.frac (211660844370754636770484846685030878909306041) (25475898858682115980209165386272176025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211660844370754636770484846685030878909306041 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 25475898858682115980209165386272176025000000) * (25475898858682115980209165386272176025000000 : Int) = (212902792419602697934387346685030878909306041 : Int) * 25475898858682115980209165386272176025000000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082F00U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (212902792419602697934387346685030878909306041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082F00LogArgument = N3.frac (212902792419602697934387346685030878909306041) (25475898858682115980209165386272176025000000) := rfl
  have hInt23 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212902792419602697934387346685030878909306041 : Int) * 25475898858682115980209165386272176025000000 = (212902792419602697934387346685030878909306041 : Int) * 25475898858682115980209165386272176025000000 := rfl
  have hBridge26 : ((q11EdgeS003G006082F00U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082F00AtanArgument_exact : q11EdgeS003G006082F00U / q11EdgeS003G006082Y = q11EdgeS003G006082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G006082F00U = N3.frac (14548568464655023809429) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14548568464655023809429 : Int) * 1009473107292752321 * (1114427229050000000000 : Int) = (14548568464655023809429 : Int) * 5047365536463761605000 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082F00U / q11EdgeS003G006082Y) = N3.frac (14548568464655023809429) (1114427229050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082F00AtanArgument = N3.frac (14548568464655023809429) (1114427229050000000000) := rfl
  have hInt10 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14548568464655023809429 : Int) * 1114427229050000000000 = (14548568464655023809429 : Int) * 1114427229050000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082F00U / q11EdgeS003G006082Y) = q11EdgeS003G006082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082F00LogK : Int := 3
def q11EdgeS003G006082F00LogDown : Rat := ((574290570545 : Rat) / 549755813888)
def q11EdgeS003G006082F00LogUp : Rat := ((1148581141091 : Rat) / 1099511627776)
def q11EdgeS003G006082F00LogY : Rat := ((24534756657 : Rat) / 1124046384433)
theorem q11EdgeS003G006082F00LogK_exact : logRed q11EdgeS003G006082F00LogArgument = q11EdgeS003G006082F00LogK := by
  have hBridge1 : q11EdgeS003G006082F00LogArgument = N3.frac (212902792419602697934387346685030878909306041) (25475898858682115980209165386272176025000000) := rfl
  have hInt2 : (25475898858682115980209165386272176025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6465390333343061637822662249050452099471561 : Int) * 212902792419602697934387346685030878909306041 + (-54031446100765801319898286526892559031318933 : Int) * 25475898858682115980209165386272176025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082F00LogArgument.num = (212902792419602697934387346685030878909306041 : Int) ∧ q11EdgeS003G006082F00LogArgument.den = (25475898858682115980209165386272176025000000 : Nat) := N3.canonical hInt2 (6465390333343061637822662249050452099471561) (-54031446100765801319898286526892559031318933) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212902792419602697934387346685030878909306041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212902792419602697934387346685030878909306041 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212902792419602697934387346685030878909306041 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25475898858682115980209165386272176025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25475898858682115980209165386272176025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25475898858682115980209165386272176025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (203807190869456927841673323090177408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212902792419602697934387346685030878909306041 : Int) * 1 * (203807190869456927841673323090177408200000000 : Int) = (212902792419602697934387346685030878909306041 : Int) * 25475898858682115980209165386272176025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082F00LogArgument / pow2z (3 : Int)) = N3.frac (212902792419602697934387346685030878909306041) (203807190869456927841673323090177408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (203807190869456927841673323090177408200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203807190869456927841673323090177408199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212902792419602697934387346685030878909306041 : Int) * 3 ≤ (4 : Int) * 203807190869456927841673323090177408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176520386219019617563531252305616996072081877 rfl
  have hBridge42 : (q11EdgeS003G006082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (203807190869456927841673323090177408200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203807190869456927841673323090177408199999999 rfl
  have hInt45 : (2 : Int) * 203807190869456927841673323090177408200000000 ≤ (212902792419602697934387346685030878909306041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231093995519894238119815393874737820327918123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G006082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G006082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212902792419602697934387346685030878909306041 : Int) - (Nat.log2 25475898858682115980209165386272176025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G006082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G006082F00LogDown_exact : rdn (q11EdgeS003G006082F00LogArgument / pow2z q11EdgeS003G006082F00LogK) = q11EdgeS003G006082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G006082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F00LogArgument = N3.frac (212902792419602697934387346685030878909306041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203807190869456927841673323090177408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212902792419602697934387346685030878909306041 : Int) * 1 * (203807190869456927841673323090177408200000000 : Int) = (212902792419602697934387346685030878909306041 : Int) * 25475898858682115980209165386272176025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F00LogArgument / pow2z q11EdgeS003G006082F00LogK) = N3.frac (212902792419602697934387346685030878909306041) (203807190869456927841673323090177408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203807190869456927841673323090177408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1148581141090 : Int) * 203807190869456927841673323090177408200000000 ≤ (212902792419602697934387346685030878909306041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144928608044528109027726761500309676460194816 rfl
  have hInt18 : (212902792419602697934387346685030878909306041 : Int) * 1099511627776 < ((1148581141090 : Int)+1) * 203807190869456927841673323090177408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58878582824928818813946561589867731739805183 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082F00LogArgument / pow2z q11EdgeS003G006082F00LogK)) = N3.frac (1148581141090) 1099511627776 := root129_rdn_cert (1148581141090 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082F00LogDown = N3.frac (574290570545) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1148581141090 : Int) * 549755813888 = (574290570545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082F00LogArgument / pow2z q11EdgeS003G006082F00LogK)) = q11EdgeS003G006082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082F00LogUp_exact : rup (q11EdgeS003G006082F00LogArgument / pow2z q11EdgeS003G006082F00LogK) = q11EdgeS003G006082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G006082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F00LogArgument = N3.frac (212902792419602697934387346685030878909306041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203807190869456927841673323090177408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212902792419602697934387346685030878909306041 : Int) * 1 * (203807190869456927841673323090177408200000000 : Int) = (212902792419602697934387346685030878909306041 : Int) * 25475898858682115980209165386272176025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F00LogArgument / pow2z q11EdgeS003G006082F00LogK) = N3.frac (212902792419602697934387346685030878909306041) (203807190869456927841673323090177408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203807190869456927841673323090177408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1148581141091 : Int)-1) * 203807190869456927841673323090177408200000000 < (212902792419602697934387346685030878909306041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144928608044528109027726761500309676460194815 rfl
  have hInt18 : (212902792419602697934387346685030878909306041 : Int) * 1099511627776 ≤ (1148581141091 : Int) * 203807190869456927841673323090177408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58878582824928818813946561589867731739805184 rfl
  have hBridge19 : (rup (q11EdgeS003G006082F00LogArgument / pow2z q11EdgeS003G006082F00LogK)) = N3.frac (1148581141091) 1099511627776 := root129_rup_cert (1148581141091 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082F00LogUp = N3.frac (1148581141091) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1148581141091 : Int) * 1099511627776 = (1148581141091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082F00LogArgument / pow2z q11EdgeS003G006082F00LogK)) = q11EdgeS003G006082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082F00LogY_exact : logCoordinate q11EdgeS003G006082F00LogDown = q11EdgeS003G006082F00LogY := by
  have hBridge1 : q11EdgeS003G006082F00LogDown = N3.frac (574290570545) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((574290570545 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (24534756657 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082F00LogDown - (1 : Rat)) = N3.frac (24534756657) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((574290570545 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1124046384433 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082F00LogDown + (1 : Rat)) = N3.frac (1124046384433) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24534756657 : Int) * 549755813888 * (1124046384433 : Int) = (24534756657 : Int) * 549755813888 * (1124046384433 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082F00LogDown - (1 : Rat)) / (q11EdgeS003G006082F00LogDown + (1 : Rat))) = N3.frac (24534756657) (1124046384433) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082F00LogDown = ((q11EdgeS003G006082F00LogDown - (1 : Rat)) / (q11EdgeS003G006082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082F00LogDown = N3.frac (24534756657) (1124046384433) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt23 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24534756657 : Int) * 1124046384433 = (24534756657 : Int) * 1124046384433 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082F00LogDown = q11EdgeS003G006082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082F00LogH0 : Rat := ((177122610179323023003104186492433188883091828077483556457515485781043196909366175913695893161806360989573522713947837386004 : Rat) / 177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695)
def q11EdgeS003G006082F00LogH1 : Rat := ((140204103107293257115026709985720873519566419398532327845095664493590440128427715751429324078416023 : Rat) / 420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765)
def q11EdgeS003G006082F00LogH2 : Rat := ((22194527565546692376285270520354796347432669216525515976171395630409053344 : Rat) / 110934872256531804900366715447376488436177010493986956209594908483455574295)
def q11EdgeS003G006082F00LogH3 : Rat := ((2509530852543421745645253166271686768993922996753 : Rat) / 17560206440578849821618406522723946421208829728331)
def q11EdgeS003G006082F00LogH4 : Rat := ((13903700606483859724387220 : Rat) / 125084547161333062848417411)
def q11EdgeS003G006082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082F00LogP1 : Rat := ((601954284218205815649 : Rat) / 1263480274356899624731489)
def q11EdgeS003G006082F00LogP2 : Rat := ((362348960288652507094873358615045373291201 : Rat) / 1596382403688986347419855138429449674655348157121)
def q11EdgeS003G006082F00LogP3 : Rat := ((218117509027766903662451943445560469949973678137234193799804449 : Rat) / 2016997677391487361824849371770481607930491099890671931083543790608283169)
def q11EdgeS003G006082F00LogP4 : Rat := ((131296769022267471577760235503893377362243663015331023533094312652828784410744022401 : Rat) / 2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641)
def q11EdgeS003G006082F00LogP5 : Rat := ((79034652616962114486663242765483614299116575726388597918792738059178549731813305781165491130961332353249 : Rat) / 3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449)
def q11EdgeS003G006082F00LogP6 : Rat := ((47575247744477976719764990412108940779186530655993280232483271444816046805553131178329766491016442142469129872336470640193601 : Rat) / 4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561)
theorem q11EdgeS003G006082F00LogH6_exact : hsum (q11EdgeS003G006082F00LogY ^ 2) 6 0 = q11EdgeS003G006082F00LogH6 := by
  have hBridge1 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt2 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge6 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge8 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082F00LogH5_exact : hsum (q11EdgeS003G006082F00LogY ^ 2) 5 1 = q11EdgeS003G006082F00LogH5 := by
  have hBridge1 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt2 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge6 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge8 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601954284218205815649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1263480274356899624731489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH6)) = q11EdgeS003G006082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 5 0 q11EdgeS003G006082F00LogH6 q11EdgeS003G006082F00LogH5 q11EdgeS003G006082F00LogH6_exact hBridge32
theorem q11EdgeS003G006082F00LogH4_exact : hsum (q11EdgeS003G006082F00LogY ^ 2) 4 2 = q11EdgeS003G006082F00LogH4 := by
  have hBridge1 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt2 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge6 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge8 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F00LogH4 = N3.frac (13903700606483859724387220) (125084547161333062848417411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13898283017925895872046379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601954284218205815649 : Int) * (1 : Int) * (13898283017925895872046379 : Int) = (601954284218205815649 : Int) * 1263480274356899624731489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH5) = N3.frac (601954284218205815649) (13898283017925895872046379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13898283017925895872046379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125084547161333062848417411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13898283017925895872046379 + (601954284218205815649 : Int) * 9) * (125084547161333062848417411 : Int) = (13903700606483859724387220 : Int) * 9 * 13898283017925895872046379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH5)) = N3.frac (13903700606483859724387220) (125084547161333062848417411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125084547161333062848417411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125084547161333062848417411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13903700606483859724387220 : Int) * 125084547161333062848417411 = (13903700606483859724387220 : Int) * 125084547161333062848417411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH5)) = q11EdgeS003G006082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 4 1 q11EdgeS003G006082F00LogH5 q11EdgeS003G006082F00LogH4 q11EdgeS003G006082F00LogH5_exact hBridge32
theorem q11EdgeS003G006082F00LogH3_exact : hsum (q11EdgeS003G006082F00LogY ^ 2) 3 3 = q11EdgeS003G006082F00LogH3 := by
  have hBridge1 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt2 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge6 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge8 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F00LogH3 = N3.frac (2509530852543421745645253166271686768993922996753) (17560206440578849821618406522723946421208829728331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F00LogH4 = N3.frac (13903700606483859724387220) (125084547161333062848417411) := rfl
  have hInt19 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125084547161333062848417411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17560206440578849821618406522723946421208829728331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601954284218205815649 : Int) * (13903700606483859724387220 : Int) * (17560206440578849821618406522723946421208829728331 : Int) = (929932460728913985480805882551565964090178420 : Int) * 1263480274356899624731489 * 125084547161333062848417411 := rfl
  have hBridge23 : ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH4) = N3.frac (929932460728913985480805882551565964090178420) (17560206440578849821618406522723946421208829728331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17560206440578849821618406522723946421208829728331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17560206440578849821618406522723946421208829728331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17560206440578849821618406522723946421208829728331 + (929932460728913985480805882551565964090178420 : Int) * 7) * (17560206440578849821618406522723946421208829728331 : Int) = (2509530852543421745645253166271686768993922996753 : Int) * 7 * 17560206440578849821618406522723946421208829728331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH4)) = N3.frac (2509530852543421745645253166271686768993922996753) (17560206440578849821618406522723946421208829728331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17560206440578849821618406522723946421208829728331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17560206440578849821618406522723946421208829728331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2509530852543421745645253166271686768993922996753 : Int) * 17560206440578849821618406522723946421208829728331 = (2509530852543421745645253166271686768993922996753 : Int) * 17560206440578849821618406522723946421208829728331 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH4)) = q11EdgeS003G006082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 3 2 q11EdgeS003G006082F00LogH4 q11EdgeS003G006082F00LogH3 q11EdgeS003G006082F00LogH4_exact hBridge32
theorem q11EdgeS003G006082F00LogH2_exact : hsum (q11EdgeS003G006082F00LogY ^ 2) 2 4 = q11EdgeS003G006082F00LogH2 := by
  have hBridge1 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt2 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge6 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge8 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F00LogH2 = N3.frac (22194527565546692376285270520354796347432669216525515976171395630409053344) (110934872256531804900366715447376488436177010493986956209594908483455574295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F00LogH3 = N3.frac (2509530852543421745645253166271686768993922996753) (17560206440578849821618406522723946421208829728331) := rfl
  have hInt19 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17560206440578849821618406522723946421208829728331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22186974451306360980073343089475297687235402098797391241918981696691114859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601954284218205815649 : Int) * (2509530852543421745645253166271686768993922996753 : Int) * (22186974451306360980073343089475297687235402098797391241918981696691114859 : Int) = (1510622848066279242385486175899732039453423545624946850482786743587697 : Int) * 1263480274356899624731489 * 17560206440578849821618406522723946421208829728331 := rfl
  have hBridge23 : ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH3) = N3.frac (1510622848066279242385486175899732039453423545624946850482786743587697) (22186974451306360980073343089475297687235402098797391241918981696691114859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22186974451306360980073343089475297687235402098797391241918981696691114859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110934872256531804900366715447376488436177010493986956209594908483455574295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22186974451306360980073343089475297687235402098797391241918981696691114859 + (1510622848066279242385486175899732039453423545624946850482786743587697 : Int) * 5) * (110934872256531804900366715447376488436177010493986956209594908483455574295 : Int) = (22194527565546692376285270520354796347432669216525515976171395630409053344 : Int) * 5 * 22186974451306360980073343089475297687235402098797391241918981696691114859 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH3)) = N3.frac (22194527565546692376285270520354796347432669216525515976171395630409053344) (110934872256531804900366715447376488436177010493986956209594908483455574295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110934872256531804900366715447376488436177010493986956209594908483455574295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110934872256531804900366715447376488436177010493986956209594908483455574295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22194527565546692376285270520354796347432669216525515976171395630409053344 : Int) * 110934872256531804900366715447376488436177010493986956209594908483455574295 = (22194527565546692376285270520354796347432669216525515976171395630409053344 : Int) * 110934872256531804900366715447376488436177010493986956209594908483455574295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH3)) = q11EdgeS003G006082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 2 3 q11EdgeS003G006082F00LogH3 q11EdgeS003G006082F00LogH2 q11EdgeS003G006082F00LogH3_exact hBridge32
theorem q11EdgeS003G006082F00LogH1_exact : hsum (q11EdgeS003G006082F00LogY ^ 2) 1 5 = q11EdgeS003G006082F00LogH1 := by
  have hBridge1 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt2 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge6 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge8 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F00LogH1 = N3.frac (140204103107293257115026709985720873519566419398532327845095664493590440128427715751429324078416023) (420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F00LogH2 = N3.frac (22194527565546692376285270520354796347432669216525515976171395630409053344) (110934872256531804900366715447376488436177010493986956209594908483455574295) := rfl
  have hInt19 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110934872256531804900366715447376488436177010493986956209594908483455574295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140164022834430417423221751818971709830546769556641417976563660561026286117934031528243999665475255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601954284218205815649 : Int) * (22194527565546692376285270520354796347432669216525515976171395630409053344 : Int) * (140164022834430417423221751818971709830546769556641417976563660561026286117934031528243999665475255 : Int) = (13360090954279897268319388916387896339883280630303289510667977521384670164561407728441470980256 : Int) * 1263480274356899624731489 * 110934872256531804900366715447376488436177010493986956209594908483455574295 := rfl
  have hBridge23 : ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH2) = N3.frac (13360090954279897268319388916387896339883280630303289510667977521384670164561407728441470980256) (140164022834430417423221751818971709830546769556641417976563660561026286117934031528243999665475255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140164022834430417423221751818971709830546769556641417976563660561026286117934031528243999665475255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140164022834430417423221751818971709830546769556641417976563660561026286117934031528243999665475255 + (13360090954279897268319388916387896339883280630303289510667977521384670164561407728441470980256 : Int) * 3) * (420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765 : Int) = (140204103107293257115026709985720873519566419398532327845095664493590440128427715751429324078416023 : Int) * 3 * 140164022834430417423221751818971709830546769556641417976563660561026286117934031528243999665475255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH2)) = N3.frac (140204103107293257115026709985720873519566419398532327845095664493590440128427715751429324078416023) (420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140204103107293257115026709985720873519566419398532327845095664493590440128427715751429324078416023 : Int) * 420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765 = (140204103107293257115026709985720873519566419398532327845095664493590440128427715751429324078416023 : Int) * 420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH2)) = q11EdgeS003G006082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 1 4 q11EdgeS003G006082F00LogH2 q11EdgeS003G006082F00LogH1 q11EdgeS003G006082F00LogH2_exact hBridge32
theorem q11EdgeS003G006082F00LogH0_exact : hsum (q11EdgeS003G006082F00LogY ^ 2) 0 6 = q11EdgeS003G006082F00LogH0 := by
  have hBridge1 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt2 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge6 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge8 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F00LogH0 = N3.frac (177122610179323023003104186492433188883091828077483556457515485781043196909366175913695893161806360989573522713947837386004) (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F00LogH1 = N3.frac (140204103107293257115026709985720873519566419398532327845095664493590440128427715751429324078416023) (420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765) := rfl
  have hInt19 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (601954284218205815649 : Int) * (140204103107293257115026709985720873519566419398532327845095664493590440128427715751429324078416023 : Int) * (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 : Int) = (28132153510135412813522409793250844836726786776356331321511662074225743324003374733893210259901812525733351844888581309 : Int) * 1263480274356899624731489 * 420492068503291252269665255456915129491640308669924253929690981683078858353802094584731998996425765 := rfl
  have hBridge23 : ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH1) = N3.frac (28132153510135412813522409793250844836726786776356331321511662074225743324003374733893210259901812525733351844888581309) (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 + (28132153510135412813522409793250844836726786776356331321511662074225743324003374733893210259901812525733351844888581309 : Int) * 1) * (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 : Int) = (177122610179323023003104186492433188883091828077483556457515485781043196909366175913695893161806360989573522713947837386004 : Int) * 1 * 177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH1)) = N3.frac (177122610179323023003104186492433188883091828077483556457515485781043196909366175913695893161806360989573522713947837386004) (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177122610179323023003104186492433188883091828077483556457515485781043196909366175913695893161806360989573522713947837386004 : Int) * 177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 = (177122610179323023003104186492433188883091828077483556457515485781043196909366175913695893161806360989573522713947837386004 : Int) * 177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082F00LogY ^ 2) * q11EdgeS003G006082F00LogH1)) = q11EdgeS003G006082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 0 5 q11EdgeS003G006082F00LogH1 q11EdgeS003G006082F00LogH0 q11EdgeS003G006082F00LogH1_exact hBridge32
theorem q11EdgeS003G006082F00LogP0_exact : (q11EdgeS003G006082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082F00LogP0 := by
  have hBridge1 : q11EdgeS003G006082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082F00LogP1_exact : (q11EdgeS003G006082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082F00LogP1 := by
  have hBridge1 : q11EdgeS003G006082F00LogP1 = N3.frac (601954284218205815649) (1263480274356899624731489) := rfl
  have hBridge2 : q11EdgeS003G006082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt4 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge8 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge10 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (601954284218205815649 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1 * 1263480274356899624731489 := rfl
  have hBridge15 : (q11EdgeS003G006082F00LogP0 * (q11EdgeS003G006082F00LogY ^ 2)) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (601954284218205815649 : Int) * 1263480274356899624731489 = (601954284218205815649 : Int) * 1263480274356899624731489 := rfl
  have hBridge19 : (q11EdgeS003G006082F00LogP0 * (q11EdgeS003G006082F00LogY ^ 2)) = q11EdgeS003G006082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 0 q11EdgeS003G006082F00LogP0 q11EdgeS003G006082F00LogP1 q11EdgeS003G006082F00LogP0_exact hBridge19
theorem q11EdgeS003G006082F00LogP2_exact : (q11EdgeS003G006082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082F00LogP2 := by
  have hBridge1 : q11EdgeS003G006082F00LogP2 = N3.frac (362348960288652507094873358615045373291201) (1596382403688986347419855138429449674655348157121) := rfl
  have hBridge2 : q11EdgeS003G006082F00LogP1 = N3.frac (601954284218205815649) (1263480274356899624731489) := rfl
  have hBridge3 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt4 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge8 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge10 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge9.trans hBridge8
  have hInt11 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1596382403688986347419855138429449674655348157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601954284218205815649 : Int) * (601954284218205815649 : Int) * (1596382403688986347419855138429449674655348157121 : Int) = (362348960288652507094873358615045373291201 : Int) * 1263480274356899624731489 * 1263480274356899624731489 := rfl
  have hBridge15 : (q11EdgeS003G006082F00LogP1 * (q11EdgeS003G006082F00LogY ^ 2)) = N3.frac (362348960288652507094873358615045373291201) (1596382403688986347419855138429449674655348157121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1596382403688986347419855138429449674655348157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1596382403688986347419855138429449674655348157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (362348960288652507094873358615045373291201 : Int) * 1596382403688986347419855138429449674655348157121 = (362348960288652507094873358615045373291201 : Int) * 1596382403688986347419855138429449674655348157121 := rfl
  have hBridge19 : (q11EdgeS003G006082F00LogP1 * (q11EdgeS003G006082F00LogY ^ 2)) = q11EdgeS003G006082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 1 q11EdgeS003G006082F00LogP1 q11EdgeS003G006082F00LogP2 q11EdgeS003G006082F00LogP1_exact hBridge19
theorem q11EdgeS003G006082F00LogP3_exact : (q11EdgeS003G006082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082F00LogP3 := by
  have hBridge1 : q11EdgeS003G006082F00LogP3 = N3.frac (218117509027766903662451943445560469949973678137234193799804449) (2016997677391487361824849371770481607930491099890671931083543790608283169) := rfl
  have hBridge2 : q11EdgeS003G006082F00LogP2 = N3.frac (362348960288652507094873358615045373291201) (1596382403688986347419855138429449674655348157121) := rfl
  have hBridge3 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt4 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge8 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge10 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge9.trans hBridge8
  have hInt11 : (1596382403688986347419855138429449674655348157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2016997677391487361824849371770481607930491099890671931083543790608283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (362348960288652507094873358615045373291201 : Int) * (601954284218205815649 : Int) * (2016997677391487361824849371770481607930491099890671931083543790608283169 : Int) = (218117509027766903662451943445560469949973678137234193799804449 : Int) * 1596382403688986347419855138429449674655348157121 * 1263480274356899624731489 := rfl
  have hBridge15 : (q11EdgeS003G006082F00LogP2 * (q11EdgeS003G006082F00LogY ^ 2)) = N3.frac (218117509027766903662451943445560469949973678137234193799804449) (2016997677391487361824849371770481607930491099890671931083543790608283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2016997677391487361824849371770481607930491099890671931083543790608283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2016997677391487361824849371770481607930491099890671931083543790608283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218117509027766903662451943445560469949973678137234193799804449 : Int) * 2016997677391487361824849371770481607930491099890671931083543790608283169 = (218117509027766903662451943445560469949973678137234193799804449 : Int) * 2016997677391487361824849371770481607930491099890671931083543790608283169 := rfl
  have hBridge19 : (q11EdgeS003G006082F00LogP2 * (q11EdgeS003G006082F00LogY ^ 2)) = q11EdgeS003G006082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 2 q11EdgeS003G006082F00LogP2 q11EdgeS003G006082F00LogP3 q11EdgeS003G006082F00LogP2_exact hBridge19
theorem q11EdgeS003G006082F00LogP4_exact : (q11EdgeS003G006082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082F00LogP4 := by
  have hBridge1 : q11EdgeS003G006082F00LogP4 = N3.frac (131296769022267471577760235503893377362243663015331023533094312652828784410744022401) (2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641) := rfl
  have hBridge2 : q11EdgeS003G006082F00LogP3 = N3.frac (218117509027766903662451943445560469949973678137234193799804449) (2016997677391487361824849371770481607930491099890671931083543790608283169) := rfl
  have hBridge3 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt4 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge8 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge10 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge9.trans hBridge8
  have hInt11 : (2016997677391487361824849371770481607930491099890671931083543790608283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (218117509027766903662451943445560469949973678137234193799804449 : Int) * (601954284218205815649 : Int) * (2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641 : Int) = (131296769022267471577760235503893377362243663015331023533094312652828784410744022401 : Int) * 2016997677391487361824849371770481607930491099890671931083543790608283169 * 1263480274356899624731489 := rfl
  have hBridge15 : (q11EdgeS003G006082F00LogP3 * (q11EdgeS003G006082F00LogY ^ 2)) = N3.frac (131296769022267471577760235503893377362243663015331023533094312652828784410744022401) (2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131296769022267471577760235503893377362243663015331023533094312652828784410744022401 : Int) * 2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641 = (131296769022267471577760235503893377362243663015331023533094312652828784410744022401 : Int) * 2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641 := rfl
  have hBridge19 : (q11EdgeS003G006082F00LogP3 * (q11EdgeS003G006082F00LogY ^ 2)) = q11EdgeS003G006082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 3 q11EdgeS003G006082F00LogP3 q11EdgeS003G006082F00LogP4 q11EdgeS003G006082F00LogP3_exact hBridge19
theorem q11EdgeS003G006082F00LogP5_exact : (q11EdgeS003G006082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082F00LogP5 := by
  have hBridge1 : q11EdgeS003G006082F00LogP5 = N3.frac (79034652616962114486663242765483614299116575726388597918792738059178549731813305781165491130961332353249) (3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449) := rfl
  have hBridge2 : q11EdgeS003G006082F00LogP4 = N3.frac (131296769022267471577760235503893377362243663015331023533094312652828784410744022401) (2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641) := rfl
  have hBridge3 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt4 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge8 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge10 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge9.trans hBridge8
  have hInt11 : (2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131296769022267471577760235503893377362243663015331023533094312652828784410744022401 : Int) * (601954284218205815649 : Int) * (3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449 : Int) = (79034652616962114486663242765483614299116575726388597918792738059178549731813305781165491130961332353249 : Int) * 2548436778807825771331304578526758360555395810120753054119339282927750656689709664149890903008641 * 1263480274356899624731489 := rfl
  have hBridge15 : (q11EdgeS003G006082F00LogP4 * (q11EdgeS003G006082F00LogY ^ 2)) = N3.frac (79034652616962114486663242765483614299116575726388597918792738059178549731813305781165491130961332353249) (3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79034652616962114486663242765483614299116575726388597918792738059178549731813305781165491130961332353249 : Int) * 3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449 = (79034652616962114486663242765483614299116575726388597918792738059178549731813305781165491130961332353249 : Int) * 3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449 := rfl
  have hBridge19 : (q11EdgeS003G006082F00LogP4 * (q11EdgeS003G006082F00LogY ^ 2)) = q11EdgeS003G006082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 4 q11EdgeS003G006082F00LogP4 q11EdgeS003G006082F00LogP5 q11EdgeS003G006082F00LogP4_exact hBridge19
theorem q11EdgeS003G006082F00LogP6_exact : (q11EdgeS003G006082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082F00LogP6 := by
  have hBridge1 : q11EdgeS003G006082F00LogP6 = N3.frac (47575247744477976719764990412108940779186530655993280232483271444816046805553131178329766491016442142469129872336470640193601) (4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561) := rfl
  have hBridge2 : q11EdgeS003G006082F00LogP5 = N3.frac (79034652616962114486663242765483614299116575726388597918792738059178549731813305781165491130961332353249) (3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449) := rfl
  have hBridge3 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hInt4 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge8 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge10 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge9.trans hBridge8
  have hInt11 : (3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79034652616962114486663242765483614299116575726388597918792738059178549731813305781165491130961332353249 : Int) * (601954284218205815649 : Int) * (4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561 : Int) = (47575247744477976719764990412108940779186530655993280232483271444816046805553131178329766491016442142469129872336470640193601 : Int) * 3219899600469325228914375710593453418877365478012858184112617711253981293928039500708399999119026530491777988401871796449 * 1263480274356899624731489 := rfl
  have hBridge15 : (q11EdgeS003G006082F00LogP5 * (q11EdgeS003G006082F00LogY ^ 2)) = N3.frac (47575247744477976719764990412108940779186530655993280232483271444816046805553131178329766491016442142469129872336470640193601) (4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47575247744477976719764990412108940779186530655993280232483271444816046805553131178329766491016442142469129872336470640193601 : Int) * 4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561 = (47575247744477976719764990412108940779186530655993280232483271444816046805553131178329766491016442142469129872336470640193601 : Int) * 4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561 := rfl
  have hBridge19 : (q11EdgeS003G006082F00LogP5 * (q11EdgeS003G006082F00LogY ^ 2)) = q11EdgeS003G006082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00LogY ^ 2) 5 q11EdgeS003G006082F00LogP5 q11EdgeS003G006082F00LogP6 q11EdgeS003G006082F00LogP5_exact hBridge19
def q11EdgeS003G006082F00LogPositive : QI := ⟨((1167188121791 : Rat) / 549755813888), ((18237314403 : Rat) / 8589934592)⟩
theorem q11EdgeS003G006082F00LogPositive_exact : logPos q11EdgeS003G006082F00LogArgument q11EdgeS003G006082F00LogK = q11EdgeS003G006082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082F00LogArgument q11EdgeS003G006082F00LogK q11EdgeS003G006082F00LogDown q11EdgeS003G006082F00LogUp q11EdgeS003G006082F00LogY q11EdgeS003G006082F00LogH0 q11EdgeS003G006082F00LogP6 q11EdgeS003G006082F00LogPositive
    q11EdgeS003G006082F00LogDown_exact q11EdgeS003G006082F00LogUp_exact q11EdgeS003G006082F00LogY_exact q11EdgeS003G006082F00LogH0_exact q11EdgeS003G006082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F00LogDown = N3.frac (574290570545) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G006082F00LogUp = N3.frac (1148581141091) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082F00LogY = N3.frac (24534756657) (1124046384433) := rfl
  have hBridge7 : q11EdgeS003G006082F00LogH0 = N3.frac (177122610179323023003104186492433188883091828077483556457515485781043196909366175913695893161806360989573522713947837386004) (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695) := rfl
  have hBridge8 : q11EdgeS003G006082F00LogP6 = N3.frac (47575247744477976719764990412108940779186530655993280232483271444816046805553131178329766491016442142469129872336470640193601) (4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (574290570545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574290570544 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1124046384433 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124046384432 rfl
  have hInt15 : (0 : Int) * 1124046384433 ≤ (24534756657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24534756657 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G006082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24534756657 : Int) * (177122610179323023003104186492433188883091828077483556457515485781043196909366175913695893161806360989573522713947837386004 : Int) * (199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935 : Int) = (4345660139202361502378774571209794661077175623666339198604063402447038419776633610149183372225189393433884093996972410057015117628628 : Int) * 1124046384433 * 177094478025812887590290664082639938038255101290707200126193974118968971166042172538961999951546459177047789362102948804695 := rfl
  have hBridge21 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogH0) = N3.frac (4345660139202361502378774571209794661077175623666339198604063402447038419776633610149183372225189393433884093996972410057015117628628) (199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4345660139202361502378774571209794661077175623666339198604063402447038419776633610149183372225189393433884093996972410057015117628628 : Int) * (199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935 : Int) = (8691320278404723004757549142419589322154351247332678397208126804894076839553267220298366744450378786867768187993944820114030235257256 : Int) * 1 * 199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogH0)) = N3.frac (8691320278404723004757549142419589322154351247332678397208126804894076839553267220298366744450378786867768187993944820114030235257256) (199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4572935009641334642943141699779056546581230310342110682436396440449788574358745400156693384080239317224339440894970313801542514813786930459878519203108972913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24534756657 : Int) * (47575247744477976719764990412108940779186530655993280232483271444816046805553131178329766491016442142469129872336470640193601 : Int) * (4572935009641334642943141699779056546581230310342110682436396440449788574358745400156693384080239317224339440894970313801542514813786930459878519203108972913 : Int) = (1167247126307255274315145121989031008191365500056865709131185451721838512502968269744720492556721184551399826552304783183375003903551857 : Int) * 1124046384433 * 4068279630602654527904421681940522089968294622782967923120307221893696823883714993931286728562610779019888714467283496405259341032949433688682561 := rfl
  have hBridge31 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) = N3.frac (1167247126307255274315145121989031008191365500056865709131185451721838512502968269744720492556721184551399826552304783183375003903551857) (4572935009641334642943141699779056546581230310342110682436396440449788574358745400156693384080239317224339440894970313801542514813786930459878519203108972913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1124046384433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24534756657 : Int) * (24534756657 : Int) * (1263480274356899624731489 : Int) = (601954284218205815649 : Int) * 1124046384433 * 1124046384433 := rfl
  have hBridge36 : (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) = N3.frac (601954284218205815649) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G006082F00LogY ^ 2) = (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogY) := pow_two q11EdgeS003G006082F00LogY
  have hBridge38 : (q11EdgeS003G006082F00LogY ^ 2) = N3.frac (601954284218205815649) (1263480274356899624731489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1263480274356899624731489 - (601954284218205815649 : Int) * 1) * (1263480274356899624731489 : Int) = (1262878320072681418915840 : Int) * 1 * 1263480274356899624731489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2)) = N3.frac (1262878320072681418915840) (1263480274356899624731489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4572935009641334642943141699779056546581230310342110682436396440449788574358745400156693384080239317224339440894970313801542514813786930459878519203108972913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1263480274356899624731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4570756346565723017152627974093355584576119670797638024349437914259706121570981196071003679648107987840329939860000858089032154744155461265474419581811425280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1262878320072681418915840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1167247126307255274315145121989031008191365500056865709131185451721838512502968269744720492556721184551399826552304783183375003903551857 : Int) * 1263480274356899624731489 * (4570756346565723017152627974093355584576119670797638024349437914259706121570981196071003679648107987840329939860000858089032154744155461265474419581811425280 : Int) = (1167247126307255274315145121989031008191365500056865709131185451721838512502968269744720492556721184551399826552304783183375003903551857 : Int) * 4572935009641334642943141699779056546581230310342110682436396440449788574358745400156693384080239317224339440894970313801542514813786930459878519203108972913 * (1262878320072681418915840 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) / ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2))) = N3.frac (1167247126307255274315145121989031008191365500056865709131185451721838512502968269744720492556721184551399826552304783183375003903551857) (4570756346565723017152627974093355584576119670797638024349437914259706121570981196071003679648107987840329939860000858089032154744155461265474419581811425280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4570756346565723017152627974093355584576119670797638024349437914259706121570981196071003679648107987840329939860000858089032154744155461265474419581811425280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2285378173282861508576313987046677792288059835398819012174718957129853060785490598035501839824053993920164969930000429044516077372077730632737209790905712640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1167247126307255274315145121989031008191365500056865709131185451721838512502968269744720492556721184551399826552304783183375003903551857 : Int) * (2285378173282861508576313987046677792288059835398819012174718957129853060785490598035501839824053993920164969930000429044516077372077730632737209790905712640 : Int) = (1167247126307255274315145121989031008191365500056865709131185451721838512502968269744720492556721184551399826552304783183375003903551857 : Int) * 1 * 4570756346565723017152627974093355584576119670797638024349437914259706121570981196071003679648107987840329939860000858089032154744155461265474419581811425280 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) / ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2)))) = N3.frac (1167247126307255274315145121989031008191365500056865709131185451721838512502968269744720492556721184551399826552304783183375003903551857) (2285378173282861508576313987046677792288059835398819012174718957129853060785490598035501839824053993920164969930000429044516077372077730632737209790905712640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G006082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G006082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G006082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G006082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1148581141091 : Int) * 549755813888 - (574290570545 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G006082F00LogUp - q11EdgeS003G006082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1148581141090 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (574290570545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1148581141090 : Int) = (1 : Int) * 1099511627776 * (574290570545 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G006082F00LogUp - q11EdgeS003G006082F00LogDown) / q11EdgeS003G006082F00LogDown) = N3.frac (1) (1148581141090) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2285378173282861508576313987046677792288059835398819012174718957129853060785490598035501839824053993920164969930000429044516077372077730632737209790905712640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8691320278404723004757549142419589322154351247332678397208126804894076839553267220298366744450378786867768187993944820114030235257256 : Int) * 2285378173282861508576313987046677792288059835398819012174718957129853060785490598035501839824053993920164969930000429044516077372077730632737209790905712640 - (1167247126307255274315145121989031008191365500056865709131185451721838512502968269744720492556721184551399826552304783183375003903551857 : Int) * 199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935) * (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 : Int) = (1097607995240538635827163729405967455263045343000799771279349049470955838968411095548595033744070510516003925732610195286132203324215176218635316109762263077 : Int) * 199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935 * 2285378173282861508576313987046677792288059835398819012174718957129853060785490598035501839824053993920164969930000429044516077372077730632737209790905712640 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) / ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2))))) = N3.frac (1097607995240538635827163729405967455263045343000799771279349049470955838968411095548595033744070510516003925732610195286132203324215176218635316109762263077) (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G006082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1097607995240538635827163729405967455263045343000799771279349049470955838968411095548595033744070510516003925732610195286132203324215176218635316109762263077 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040) * (2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000 : Int) = (5090047972387400336567635272442738058210721956261297005778031177971604589423642574778920988499038714405968273396864736798533187298597767013484456852662370604677369987198229 : Int) * 25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) / ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2))))) + ((q11EdgeS003G006082F00LogK : Rat) * L2.lo)) = N3.frac (5090047972387400336567635272442738058210721956261297005778031177971604589423642574778920988499038714405968273396864736798533187298597767013484456852662370604677369987198229) (2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2285378173282861508576313987046677792288059835398819012174718957129853060785490598035501839824053993920164969930000429044516077372077730632737209790905712640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8691320278404723004757549142419589322154351247332678397208126804894076839553267220298366744450378786867768187993944820114030235257256 : Int) * 2285378173282861508576313987046677792288059835398819012174718957129853060785490598035501839824053993920164969930000429044516077372077730632737209790905712640 + (1167247126307255274315145121989031008191365500056865709131185451721838512502968269744720492556721184551399826552304783183375003903551857 : Int) * 199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935) * (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 : Int) = (1097607995240538635852843166184727071297978535684558453459559090472206884569297175486475481019135812450387776568858061346262999508365881448669566195640403931 : Int) * 199062407727964343941641674797645957073667793445937619963488897945658648640903532148820595868314518624983800251327179033445113805312935 * 2285378173282861508576313987046677792288059835398819012174718957129853060785490598035501839824053993920164969930000429044516077372077730632737209790905712640 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) / ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2))))) = N3.frac (1097607995240538635852843166184727071297978535684558453459559090472206884569297175486475481019135812450387776568858061346262999508365881448669566195640403931) (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1148581141090 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1097607995240538635852843166184727071297978535684558453459559090472206884569297175486475481019135812450387776568858061346262999508365881448669566195640403931 : Int) * 1148581141090 + (1 : Int) * 25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040) * (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 : Int) = (1097607995262425779047841553944943307478626389852059843171399992150267979756130723802436710291969580494564252220347042097859717960707222991192885667532212187 : Int) * 25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 * 1148581141090 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) / ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2))))) + ((q11EdgeS003G006082F00LogUp - q11EdgeS003G006082F00LogDown) / q11EdgeS003G006082F00LogDown)) = N3.frac (1097607995262425779047841553944943307478626389852059843171399992150267979756130723802436710291969580494564252220347042097859717960707222991192885667532212187) (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G006082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1097607995262425779047841553944943307478626389852059843171399992150267979756130723802436710291969580494564252220347042097859717960707222991192885667532212187 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040) * (2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000 : Int) = (5090047972389487657209734205114982157064653326846147358927212249944210596826967212558073556129217190712285782781204129328125029820664079892191064681856297818430147842413291 : Int) * 25139159906111476594339453857513455715168658189387009133921908528428383668640396578390520238064593933121814669230004719489676851092855036960109307699962839040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) / ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2))))) + ((q11EdgeS003G006082F00LogUp - q11EdgeS003G006082F00LogDown) / q11EdgeS003G006082F00LogDown)) + ((q11EdgeS003G006082F00LogK : Rat) * L2.hi)) = N3.frac (5090047972389487657209734205114982157064653326846147358927212249944210596826967212558073556129217190712285782781204129328125029820664079892191064681856297818430147842413291) (2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2334376243582 : Int) * 2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000 ≤ (5090047972387400336567635272442738058210721956261297005778031177971604589423642574778920988499038714405968273396864736798533187298597767013484456852662370604677369987198229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2230675449890877463927248538632074691607054423162412135773475138216048858454027261469814332217183387330759575379651578253449743426302355580154928085260473934933049374408704 rfl
  have hInt114 : (5090047972387400336567635272442738058210721956261297005778031177971604589423642574778920988499038714405968273396864736798533187298597767013484456852662370604677369987198229 : Int) * 1099511627776 < ((2334376243582 : Int)+1) * 2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166781663957949573344199010950736255350405807606460042678244959175879210530995910755233755671972375639384188089091242437628142305667004481501004121843526065066950625591295 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) / ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2))))) + ((q11EdgeS003G006082F00LogK : Rat) * L2.lo))) = N3.frac (2334376243582) 1099511627776 := root129_rdn_cert (2334376243582 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2334376243584 : Int)-1) * 2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000 < (5090047972389487657209734205114982157064653326846147358927212249944210596826967212558073556129217190712285782781204129328125029820664079892191064681856297818430147842413291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2128251652926693402347139614745601073389091108818068163290397521569900228190629322152229509286640359825776894561449777890556729975547819322779680645537547164171919547170815 rfl
  have hInt118 : (5090047972389487657209734205114982157064653326846147358927212249944210596826967212558073556129217190712285782781204129328125029820664079892191064681856297818430147842413291 : Int) * 1099511627776 ≤ (2334376243584 : Int) * 2397457113848827037271447549582810946957460230768872178451720097391928068985023172225048087889155762970143763468742820691077885731969360061655932207104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269205460922133634924307934837209873568369121950804015161322575822027840794393850072818578602515403144366868907293042800521155756421540738876251561566452835828080452829184 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) / ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2))))) + ((q11EdgeS003G006082F00LogUp - q11EdgeS003G006082F00LogDown) / q11EdgeS003G006082F00LogDown)) + ((q11EdgeS003G006082F00LogK : Rat) * L2.hi))) = N3.frac (2334376243584) 1099511627776 := root129_rup_cert (2334376243584 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G006082F00LogPositive.lo = N3.frac (1167188121791) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G006082F00LogPositive.hi = N3.frac (18237314403) (8589934592) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2334376243582 : Int) * 549755813888 = (1167188121791 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) / ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2))))) + ((q11EdgeS003G006082F00LogK : Rat) * L2.lo))) = q11EdgeS003G006082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2334376243584 : Int) * 8589934592 = (18237314403 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082F00LogY * q11EdgeS003G006082F00LogP6) / ((1 : Rat) - (q11EdgeS003G006082F00LogY ^ 2))))) + ((q11EdgeS003G006082F00LogUp - q11EdgeS003G006082F00LogDown) / q11EdgeS003G006082F00LogDown)) + ((q11EdgeS003G006082F00LogK : Rat) * L2.hi))) = q11EdgeS003G006082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G006082F00LogValue : QI := ⟨((1167188121791 : Rat) / 549755813888), ((18237314403 : Rat) / 8589934592)⟩
theorem q11EdgeS003G006082F00LogValue_exact : logI q11EdgeS003G006082F00LogArgument = q11EdgeS003G006082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082F00LogArgument q11EdgeS003G006082F00LogK q11EdgeS003G006082F00LogPositive q11EdgeS003G006082F00LogValue q11EdgeS003G006082F00LogK_exact q11EdgeS003G006082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F00LogArgument = N3.frac (212902792419602697934387346685030878909306041) (25475898858682115980209165386272176025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt7 : (0 : Int) * 25475898858682115980209165386272176025000000 < (212902792419602697934387346685030878909306041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212902792419602697934387346685030878909306040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082F00LogPositive.lo = N3.frac (1167188121791) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G006082F00LogPositive.hi = N3.frac (18237314403) (8589934592) := rfl
  have hBridge11 : q11EdgeS003G006082F00LogValue.lo = N3.frac (1167188121791) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G006082F00LogValue.hi = N3.frac (18237314403) (8589934592) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1167188121791 : Int) * 549755813888 = (1167188121791 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G006082F00LogPositive.lo = q11EdgeS003G006082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18237314403 : Int) * 8589934592 = (18237314403 : Int) * 8589934592 := rfl
  have hBridge20 : q11EdgeS003G006082F00LogPositive.hi = q11EdgeS003G006082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082F00AtanMagnitude : Rat := ((14548568464655023809429 : Rat) / 1114427229050000000000)
def q11EdgeS003G006082F00AtanReduced : Rat := ((1114427229050000000000 : Rat) / 14548568464655023809429)
def q11EdgeS003G006082F00AtanRatio : Rat := ((1114427229050000000000 : Rat) / 14548568464655023809429)
def q11EdgeS003G006082F00AtanDown : Rat := ((84223110997 : Rat) / 1099511627776)
def q11EdgeS003G006082F00AtanUp : Rat := ((42111555499 : Rat) / 549755813888)
def q11EdgeS003G006082F00AtanIndex : Nat := 0
theorem q11EdgeS003G006082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082F00AtanArgument = q11EdgeS003G006082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082F00AtanArgument = N3.frac (14548568464655023809429) (1114427229050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (0 : Int) * 1114427229050000000000 ≤ (14548568464655023809429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14548568464655023809429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082F00AtanMagnitude = N3.frac (14548568464655023809429) (1114427229050000000000) := rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14548568464655023809429 : Int) * 1114427229050000000000 = (14548568464655023809429 : Int) * 1114427229050000000000 := rfl
  have hBridge11 : q11EdgeS003G006082F00AtanArgument = q11EdgeS003G006082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082F00AtanMagnitude = q11EdgeS003G006082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G006082F00AtanMagnitude = N3.frac (14548568464655023809429) (1114427229050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (1 : Int) * 1114427229050000000000 < (14548568464655023809429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13434141235605023809428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14548568464655023809429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14548568464655023809429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1114427229050000000000 * (14548568464655023809429 : Int) = (1114427229050000000000 : Int) * 1 * (14548568464655023809429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082F00AtanMagnitude) = N3.frac (1114427229050000000000) (14548568464655023809429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082F00AtanReduced = N3.frac (1114427229050000000000) (14548568464655023809429) := rfl
  have hInt14 : (14548568464655023809429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14548568464655023809429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114427229050000000000 : Int) * 14548568464655023809429 = (1114427229050000000000 : Int) * 14548568464655023809429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082F00AtanMagnitude) = q11EdgeS003G006082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082F00AtanIndex_exact : atIdx q11EdgeS003G006082F00AtanReduced = q11EdgeS003G006082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G006082F00AtanReduced = N3.frac (1114427229050000000000) (14548568464655023809429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14548568464655023809429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14548568464655023809428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1114427229050000000000 : Int) * 8 < (1 : Int) * 14548568464655023809429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5633150632255023809428 rfl
  have hBridge13 : q11EdgeS003G006082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G006082F00AtanIndex]
theorem q11EdgeS003G006082F00AtanRatio_exact : (q11EdgeS003G006082F00AtanReduced - (q11EdgeS003G006082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082F00AtanReduced * ((q11EdgeS003G006082F00AtanIndex : Rat) / 4)) = q11EdgeS003G006082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G006082F00AtanReduced = N3.frac (1114427229050000000000) (14548568464655023809429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G006082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G006082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G006082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14548568464655023809429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14548568464655023809429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1114427229050000000000 : Int) * 1 - (0 : Int) * 14548568464655023809429) * (14548568464655023809429 : Int) = (1114427229050000000000 : Int) * 14548568464655023809429 * 1 := rfl
  have hBridge16 : (q11EdgeS003G006082F00AtanReduced - ((q11EdgeS003G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114427229050000000000) (14548568464655023809429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14548568464655023809429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114427229050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14548568464655023809429 * 1 := rfl
  have hBridge22 : (q11EdgeS003G006082F00AtanReduced * ((q11EdgeS003G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082F00AtanReduced * ((q11EdgeS003G006082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14548568464655023809429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14548568464655023809429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1114427229050000000000 : Int) * 1 * (14548568464655023809429 : Int) = (1114427229050000000000 : Int) * 14548568464655023809429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082F00AtanReduced - ((q11EdgeS003G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082F00AtanReduced * ((q11EdgeS003G006082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1114427229050000000000) (14548568464655023809429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082F00AtanRatio = N3.frac (1114427229050000000000) (14548568464655023809429) := rfl
  have hInt35 : (14548568464655023809429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14548568464655023809429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1114427229050000000000 : Int) * 14548568464655023809429 = (1114427229050000000000 : Int) * 14548568464655023809429 := rfl
  have hBridge38 : ((q11EdgeS003G006082F00AtanReduced - ((q11EdgeS003G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082F00AtanReduced * ((q11EdgeS003G006082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082F00AtanDown_exact : rdn q11EdgeS003G006082F00AtanRatio = q11EdgeS003G006082F00AtanDown := by
  have hBridge1 : q11EdgeS003G006082F00AtanRatio = N3.frac (1114427229050000000000) (14548568464655023809429) := rfl
  have hInt2 : 0 < (14548568464655023809429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84223110997 : Int) * 14548568464655023809429 ≤ (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4568752477583557809287 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 < ((84223110997 : Int)+1) * 14548568464655023809429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9979815987071466000141 rfl
  have hBridge5 : (rdn q11EdgeS003G006082F00AtanRatio) = N3.frac (84223110997) 1099511627776 := root129_rdn_cert (84223110997 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84223110997 : Int) * 1099511627776 = (84223110997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082F00AtanRatio) = q11EdgeS003G006082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082F00AtanUp_exact : rup q11EdgeS003G006082F00AtanRatio = q11EdgeS003G006082F00AtanUp := by
  have hBridge1 : q11EdgeS003G006082F00AtanRatio = N3.frac (1114427229050000000000) (14548568464655023809429) := rfl
  have hInt2 : 0 < (14548568464655023809429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84223110998 : Int)-1) * 14548568464655023809429 < (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4568752477583557809286 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 ≤ (84223110998 : Int) * 14548568464655023809429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9979815987071466000142 rfl
  have hBridge5 : (rup q11EdgeS003G006082F00AtanRatio) = N3.frac (84223110998) 1099511627776 := root129_rup_cert (84223110998 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082F00AtanUp = N3.frac (42111555499) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84223110998 : Int) * 549755813888 = (42111555499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082F00AtanRatio) = q11EdgeS003G006082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082F00AtanH0 : Rat := ((8930056975625704923030372368174434864369304570781257867393964788778613429615666342983583746681895366880850791530673484150973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G006082F00AtanH1 : Rat := ((2458415764969596003196410323839688747011318543497880237424419261871554407967109876485839463290172763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G006082F00AtanH2 : Rat := ((1219316554800973626375105174433996979026169248633684495922013581008333425613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G006082F00AtanH3 : Rat := ((144031514445842746049024782042832136853647746767759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G006082F00AtanH4 : Rat := ((13234342223926804080761855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G006082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082F00AtanP1 : Rat := ((7093532426012982334009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G006082F00AtanP2 : Rat := ((50318202278897626690516176692664321238012081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G006082F00AtanP3 : Rat := ((356933799484040658172336640008973473313560989511667651222719162729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G006082F00AtanP4 : Rat := ((2531921480580058312051855099780871733668175831017437886038649943960506007973752701950561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G006082F00AtanP5 : Rat := ((17960267122613443175856112867820833070355466481147359365468065587686896862385553769491584377272874408706929049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G006082F00AtanP6 : Rat := ((127401737214113343218120386014505437124674093753262899005439766834582609956732055550635306681872120810888540664072184604706782727441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G006082F00AtanH6_exact : hsum (-q11EdgeS003G006082F00AtanDown ^ 2) 6 0 = q11EdgeS003G006082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge8 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (-7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082F00AtanH5_exact : hsum (-q11EdgeS003G006082F00AtanDown ^ 2) 5 1 = q11EdgeS003G006082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge8 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (-7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7093532426012982334009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH6)) = q11EdgeS003G006082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F00AtanDown ^ 2) 5 0 q11EdgeS003G006082F00AtanH6 q11EdgeS003G006082F00AtanH5 q11EdgeS003G006082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ebc0a35da76c909a : q11EdgeS003G006082F00AtanH4 = N3.frac (13234342223926804080761855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanH4_exact : hsum (-q11EdgeS003G006082F00AtanDown ^ 2) 4 2 = q11EdgeS003G006082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge8 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (-7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F00AtanH4 = N3.frac (13234342223926804080761855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebc0a35da76c909a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7093532426012982334009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7093532426012982334009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH5) = N3.frac (-7093532426012982334009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7093532426012982334009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13234342223926804080761855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH5)) = N3.frac (13234342223926804080761855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13234342223926804080761855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13234342223926804080761855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH5)) = q11EdgeS003G006082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F00AtanDown ^ 2) 4 1 q11EdgeS003G006082F00AtanH5 q11EdgeS003G006082F00AtanH4 q11EdgeS003G006082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_72a7cc9e9fec9b1f : q11EdgeS003G006082F00AtanH3 = N3.frac (144031514445842746049024782042832136853647746767759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanH3_exact : hsum (-q11EdgeS003G006082F00AtanDown ^ 2) 3 3 = q11EdgeS003G006082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge8 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (-7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F00AtanH3 = N3.frac (144031514445842746049024782042832136853647746767759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72a7cc9e9fec9b1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F00AtanH4 = N3.frac (13234342223926804080761855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebc0a35da76c909a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7093532426012982334009 : Int) * (13234342223926804080761855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-93878235702377550448573770868554584612796426695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH4) = N3.frac (-93878235702377550448573770868554584612796426695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-93878235702377550448573770868554584612796426695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144031514445842746049024782042832136853647746767759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH4)) = N3.frac (144031514445842746049024782042832136853647746767759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144031514445842746049024782042832136853647746767759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144031514445842746049024782042832136853647746767759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH4)) = q11EdgeS003G006082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F00AtanDown ^ 2) 3 2 q11EdgeS003G006082F00AtanH4 q11EdgeS003G006082F00AtanH3 q11EdgeS003G006082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_291c1e6432633145 : q11EdgeS003G006082F00AtanH2 = N3.frac (1219316554800973626375105174433996979026169248633684495922013581008333425613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanH2_exact : hsum (-q11EdgeS003G006082F00AtanDown ^ 2) 2 4 = q11EdgeS003G006082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge8 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (-7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F00AtanH2 = N3.frac (1219316554800973626375105174433996979026169248633684495922013581008333425613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_291c1e6432633145
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F00AtanH3 = N3.frac (144031514445842746049024782042832136853647746767759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72a7cc9e9fec9b1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7093532426012982334009 : Int) * (144031514445842746049024782042832136853647746767759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1021692218089342805223998716169110488455418380223888411251903297490415831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH3) = N3.frac (-1021692218089342805223998716169110488455418380223888411251903297490415831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1021692218089342805223998716169110488455418380223888411251903297490415831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219316554800973626375105174433996979026169248633684495922013581008333425613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH3)) = N3.frac (1219316554800973626375105174433996979026169248633684495922013581008333425613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219316554800973626375105174433996979026169248633684495922013581008333425613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219316554800973626375105174433996979026169248633684495922013581008333425613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH3)) = q11EdgeS003G006082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F00AtanDown ^ 2) 2 3 q11EdgeS003G006082F00AtanH3 q11EdgeS003G006082F00AtanH2 q11EdgeS003G006082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a052bde27dabcee : q11EdgeS003G006082F00AtanH1 = N3.frac (2458415764969596003196410323839688747011318543497880237424419261871554407967109876485839463290172763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanH1_exact : hsum (-q11EdgeS003G006082F00AtanDown ^ 2) 1 5 = q11EdgeS003G006082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge8 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (-7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F00AtanH1 = N3.frac (2458415764969596003196410323839688747011318543497880237424419261871554407967109876485839463290172763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a052bde27dabcee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F00AtanH2 = N3.frac (1219316554800973626375105174433996979026169248633684495922013581008333425613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_291c1e6432633145
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7093532426012982334009 : Int) * (1219316554800973626375105174433996979026169248633684495922013581008333425613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8649261519055141969839746786143945354805179824053711864413795163109375309529958790681747121572517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH2) = N3.frac (-8649261519055141969839746786143945354805179824053711864413795163109375309529958790681747121572517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8649261519055141969839746786143945354805179824053711864413795163109375309529958790681747121572517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458415764969596003196410323839688747011318543497880237424419261871554407967109876485839463290172763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH2)) = N3.frac (2458415764969596003196410323839688747011318543497880237424419261871554407967109876485839463290172763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458415764969596003196410323839688747011318543497880237424419261871554407967109876485839463290172763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458415764969596003196410323839688747011318543497880237424419261871554407967109876485839463290172763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH2)) = q11EdgeS003G006082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F00AtanDown ^ 2) 1 4 q11EdgeS003G006082F00AtanH2 q11EdgeS003G006082F00AtanH1 q11EdgeS003G006082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_62dca28d7478a0d4 : q11EdgeS003G006082F00AtanH0 = N3.frac (8930056975625704923030372368174434864369304570781257867393964788778613429615666342983583746681895366880850791530673484150973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanH0_exact : hsum (-q11EdgeS003G006082F00AtanDown ^ 2) 0 6 = q11EdgeS003G006082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge8 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (-7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F00AtanH0 = N3.frac (8930056975625704923030372368174434864369304570781257867393964788778613429615666342983583746681895366880850791530673484150973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62dca28d7478a0d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F00AtanH1 = N3.frac (2458415764969596003196410323839688747011318543497880237424419261871554407967109876485839463290172763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a052bde27dabcee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7093532426012982334009 : Int) * (2458415764969596003196410323839688747011318543497880237424419261871554407967109876485839463290172763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-17438851945433340127387562816001280183126001372001604564269881634730580672688396408137402433782219044553699354896580396867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH1) = N3.frac (-17438851945433340127387562816001280183126001372001604564269881634730580672688396408137402433782219044553699354896580396867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-17438851945433340127387562816001280183126001372001604564269881634730580672688396408137402433782219044553699354896580396867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8930056975625704923030372368174434864369304570781257867393964788778613429615666342983583746681895366880850791530673484150973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH1)) = N3.frac (8930056975625704923030372368174434864369304570781257867393964788778613429615666342983583746681895366880850791530673484150973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8930056975625704923030372368174434864369304570781257867393964788778613429615666342983583746681895366880850791530673484150973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8930056975625704923030372368174434864369304570781257867393964788778613429615666342983583746681895366880850791530673484150973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082F00AtanDown ^ 2)) * q11EdgeS003G006082F00AtanH1)) = q11EdgeS003G006082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F00AtanDown ^ 2) 0 5 q11EdgeS003G006082F00AtanH1 q11EdgeS003G006082F00AtanH0 q11EdgeS003G006082F00AtanH1_exact hBridge33
theorem q11EdgeS003G006082F00AtanP0_exact : (q11EdgeS003G006082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G006082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe269b8350954dd9 : q11EdgeS003G006082F00AtanP1 = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanP1_exact : (q11EdgeS003G006082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G006082F00AtanP1 = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe269b8350954dd9
  have hBridge2 : q11EdgeS003G006082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge10 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7093532426012982334009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F00AtanP0 * (q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7093532426012982334009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7093532426012982334009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F00AtanP0 * (q11EdgeS003G006082F00AtanDown ^ 2)) = q11EdgeS003G006082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00AtanDown ^ 2) 0 q11EdgeS003G006082F00AtanP0 q11EdgeS003G006082F00AtanP1 q11EdgeS003G006082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9603153bc975db2a : q11EdgeS003G006082F00AtanP2 = N3.frac (50318202278897626690516176692664321238012081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanP2_exact : (q11EdgeS003G006082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G006082F00AtanP2 = N3.frac (50318202278897626690516176692664321238012081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9603153bc975db2a
  have hBridge2 : q11EdgeS003G006082F00AtanP1 = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe269b8350954dd9
  have hBridge3 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge10 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7093532426012982334009 : Int) * (7093532426012982334009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (50318202278897626690516176692664321238012081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F00AtanP1 * (q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (50318202278897626690516176692664321238012081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50318202278897626690516176692664321238012081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (50318202278897626690516176692664321238012081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F00AtanP1 * (q11EdgeS003G006082F00AtanDown ^ 2)) = q11EdgeS003G006082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00AtanDown ^ 2) 1 q11EdgeS003G006082F00AtanP1 q11EdgeS003G006082F00AtanP2 q11EdgeS003G006082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d8ce6d6a1a837c19 : q11EdgeS003G006082F00AtanP3 = N3.frac (356933799484040658172336640008973473313560989511667651222719162729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanP3_exact : (q11EdgeS003G006082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G006082F00AtanP3 = N3.frac (356933799484040658172336640008973473313560989511667651222719162729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8ce6d6a1a837c19
  have hBridge2 : q11EdgeS003G006082F00AtanP2 = N3.frac (50318202278897626690516176692664321238012081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9603153bc975db2a
  have hBridge3 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge10 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50318202278897626690516176692664321238012081 : Int) * (7093532426012982334009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (356933799484040658172336640008973473313560989511667651222719162729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F00AtanP2 * (q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (356933799484040658172336640008973473313560989511667651222719162729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (356933799484040658172336640008973473313560989511667651222719162729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (356933799484040658172336640008973473313560989511667651222719162729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F00AtanP2 * (q11EdgeS003G006082F00AtanDown ^ 2)) = q11EdgeS003G006082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00AtanDown ^ 2) 2 q11EdgeS003G006082F00AtanP2 q11EdgeS003G006082F00AtanP3 q11EdgeS003G006082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1ad5b930ef1bf753 : q11EdgeS003G006082F00AtanP4 = N3.frac (2531921480580058312051855099780871733668175831017437886038649943960506007973752701950561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanP4_exact : (q11EdgeS003G006082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G006082F00AtanP4 = N3.frac (2531921480580058312051855099780871733668175831017437886038649943960506007973752701950561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ad5b930ef1bf753
  have hBridge2 : q11EdgeS003G006082F00AtanP3 = N3.frac (356933799484040658172336640008973473313560989511667651222719162729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8ce6d6a1a837c19
  have hBridge3 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge10 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (356933799484040658172336640008973473313560989511667651222719162729 : Int) * (7093532426012982334009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2531921480580058312051855099780871733668175831017437886038649943960506007973752701950561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F00AtanP3 * (q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (2531921480580058312051855099780871733668175831017437886038649943960506007973752701950561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2531921480580058312051855099780871733668175831017437886038649943960506007973752701950561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2531921480580058312051855099780871733668175831017437886038649943960506007973752701950561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F00AtanP3 * (q11EdgeS003G006082F00AtanDown ^ 2)) = q11EdgeS003G006082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00AtanDown ^ 2) 3 q11EdgeS003G006082F00AtanP3 q11EdgeS003G006082F00AtanP4 q11EdgeS003G006082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9e2ed23ddfd77fe4 : q11EdgeS003G006082F00AtanP5 = N3.frac (17960267122613443175856112867820833070355466481147359365468065587686896862385553769491584377272874408706929049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanP5_exact : (q11EdgeS003G006082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G006082F00AtanP5 = N3.frac (17960267122613443175856112867820833070355466481147359365468065587686896862385553769491584377272874408706929049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e2ed23ddfd77fe4
  have hBridge2 : q11EdgeS003G006082F00AtanP4 = N3.frac (2531921480580058312051855099780871733668175831017437886038649943960506007973752701950561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ad5b930ef1bf753
  have hBridge3 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge10 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2531921480580058312051855099780871733668175831017437886038649943960506007973752701950561 : Int) * (7093532426012982334009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17960267122613443175856112867820833070355466481147359365468065587686896862385553769491584377272874408706929049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F00AtanP4 * (q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (17960267122613443175856112867820833070355466481147359365468065587686896862385553769491584377272874408706929049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17960267122613443175856112867820833070355466481147359365468065587686896862385553769491584377272874408706929049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17960267122613443175856112867820833070355466481147359365468065587686896862385553769491584377272874408706929049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F00AtanP4 * (q11EdgeS003G006082F00AtanDown ^ 2)) = q11EdgeS003G006082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00AtanDown ^ 2) 4 q11EdgeS003G006082F00AtanP4 q11EdgeS003G006082F00AtanP5 q11EdgeS003G006082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_51d50868e1620d30 : q11EdgeS003G006082F00AtanP6 = N3.frac (127401737214113343218120386014505437124674093753262899005439766834582609956732055550635306681872120810888540664072184604706782727441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanP6_exact : (q11EdgeS003G006082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G006082F00AtanP6 = N3.frac (127401737214113343218120386014505437124674093753262899005439766834582609956732055550635306681872120810888540664072184604706782727441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_51d50868e1620d30
  have hBridge2 : q11EdgeS003G006082F00AtanP5 = N3.frac (17960267122613443175856112867820833070355466481147359365468065587686896862385553769491584377272874408706929049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e2ed23ddfd77fe4
  have hBridge3 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84223110997 : Int) * (84223110997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7093532426012982334009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F00AtanDown ^ 2) = (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanDown) := pow_two q11EdgeS003G006082F00AtanDown
  have hBridge10 : (q11EdgeS003G006082F00AtanDown ^ 2) = N3.frac (7093532426012982334009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17960267122613443175856112867820833070355466481147359365468065587686896862385553769491584377272874408706929049 : Int) * (7093532426012982334009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (127401737214113343218120386014505437124674093753262899005439766834582609956732055550635306681872120810888540664072184604706782727441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F00AtanP5 * (q11EdgeS003G006082F00AtanDown ^ 2)) = N3.frac (127401737214113343218120386014505437124674093753262899005439766834582609956732055550635306681872120810888540664072184604706782727441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127401737214113343218120386014505437124674093753262899005439766834582609956732055550635306681872120810888540664072184604706782727441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (127401737214113343218120386014505437124674093753262899005439766834582609956732055550635306681872120810888540664072184604706782727441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F00AtanP5 * (q11EdgeS003G006082F00AtanDown ^ 2)) = q11EdgeS003G006082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F00AtanDown ^ 2) 5 q11EdgeS003G006082F00AtanP5 q11EdgeS003G006082F00AtanP6 q11EdgeS003G006082F00AtanP5_exact hBridge19
def q11EdgeS003G006082F00AtanSeries : QI := ⟨((11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523 : Rat) / (45045 * 2 ^ 520)), ((11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G006082F00AtanShifted : QI := ⟨((11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523 : Rat) / (45045 * 2 ^ 520)), ((11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G006082F00AtanPositive : QI := ⟨((4406820257319460125526337364146677950038006210317226107287353210483832181833865077691576990550343960447121797468333120935790244714703951033256613450098493886088093412981936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4406820257322143641538618443232545100677003704569463966369213305205530418981037509842353079800557053106784984249702830807674512569542854286299137109301517004314592832402812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G006082F00AtanValue : QI := ⟨((821524933871 : Rat) / 549755813888), ((51345308367 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_da5a71cf33a5a8f6 : q11EdgeS003G006082F00AtanSeries.lo = N3.frac (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8729147648a8e596 : q11EdgeS003G006082F00AtanSeries.hi = N3.frac (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanSeries_exact : atser q11EdgeS003G006082F00AtanRatio = q11EdgeS003G006082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082F00AtanRatio q11EdgeS003G006082F00AtanDown q11EdgeS003G006082F00AtanUp q11EdgeS003G006082F00AtanH0 q11EdgeS003G006082F00AtanP6 q11EdgeS003G006082F00AtanSeries
    q11EdgeS003G006082F00AtanDown_exact q11EdgeS003G006082F00AtanUp_exact q11EdgeS003G006082F00AtanH0_exact q11EdgeS003G006082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F00AtanDown = N3.frac (84223110997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082F00AtanUp = N3.frac (42111555499) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G006082F00AtanH0 = N3.frac (8930056975625704923030372368174434864369304570781257867393964788778613429615666342983583746681895366880850791530673484150973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62dca28d7478a0d4
  have hBridge7 : q11EdgeS003G006082F00AtanP6 = N3.frac (127401737214113343218120386014505437124674093753262899005439766834582609956732055550635306681872120810888540664072184604706782727441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_51d50868e1620d30
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (84223110997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84223110997 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G006082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (84223110997 : Int) * (8930056975625704923030372368174434864369304570781257867393964788778613429615666342983583746681895366880850791530673484150973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (752117179867657869258756393566997177839522579264609324372801403533210818942275113455223446045634403935145933888883220385812119284550081 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanH0) = N3.frac (752117179867657869258756393566997177839522579264609324372801403533210818942275113455223446045634403935145933888883220385812119284550081) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (84223110997 : Int) * (127401737214113343218120386014505437124674093753262899005439766834582609956732055550635306681872120810888540664072184604706782727441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10730170654594893660798510453008177883011430725631445473857154388906850496551801282029127388534451398815259206545499693982493930292025740768677 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanP6) = N3.frac (10730170654594893660798510453008177883011430725631445473857154388906850496551801282029127388534451398815259206545499693982493930292025740768677) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10730170654594893660798510453008177883011430725631445473857154388906850496551801282029127388534451398815259206545499693982493930292025740768677 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10730170654594893660798510453008177883011430725631445473857154388906850496551801282029127388534451398815259206545499693982493930292025740768677 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanP6) / (13 : Rat)) = N3.frac (10730170654594893660798510453008177883011430725631445473857154388906850496551801282029127388534451398815259206545499693982493930292025740768677) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((752117179867657869258756393566997177839522579264609324372801403533210818942275113455223446045634403935145933888883220385812119284550081 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10730170654594893660798510453008177883011430725631445473857154388906850496551801282029127388534451398815259206545499693982493930292025740768677 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanH0) - ((q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanP6) / (13 : Rat))) = N3.frac (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((752117179867657869258756393566997177839522579264609324372801403533210818942275113455223446045634403935145933888883220385812119284550081 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10730170654594893660798510453008177883011430725631445473857154388906850496551801282029127388534451398815259206545499693982493930292025740768677 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11820300415530810095789135251889947569563716247292608486553864782425470630486106945605927837629378172822382104026610128212281754872444454739114571998335679469133 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanH0) + ((q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanP6) / (13 : Rat))) = N3.frac (11820300415530810095789135251889947569563716247292608486553864782425470630486106945605927837629378172822382104026610128212281754872444454739114571998335679469133) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42111555499 : Int) * 1099511627776 - (84223110997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G006082F00AtanUp - q11EdgeS003G006082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11820300415530810095789135251889947569563716247292608486553864782425470630486106945605927837629378172822382104026610128212281754872444454739114571998335679469133 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanH0) + ((q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G006082F00AtanUp - q11EdgeS003G006082F00AtanDown)) = N3.frac (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G006082F00AtanSeries.lo = N3.frac (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da5a71cf33a5a8f6
  have hBridge52 : q11EdgeS003G006082F00AtanSeries.hi = N3.frac (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8729147648a8e596
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanH0) - ((q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanP6) / (13 : Rat))) = q11EdgeS003G006082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanH0) + ((q11EdgeS003G006082F00AtanDown * q11EdgeS003G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G006082F00AtanUp - q11EdgeS003G006082F00AtanDown)) = q11EdgeS003G006082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f5cf3921f011a91a : q11EdgeS003G006082F00AtanShifted.lo = N3.frac (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efacafed08efad6c : q11EdgeS003G006082F00AtanShifted.hi = N3.frac (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanShifted_exact : atanS q11EdgeS003G006082F00AtanReduced = q11EdgeS003G006082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082F00AtanReduced q11EdgeS003G006082F00AtanRatio q11EdgeS003G006082F00AtanIndex q11EdgeS003G006082F00AtanSeries q11EdgeS003G006082F00AtanShifted
    q11EdgeS003G006082F00AtanIndex_exact q11EdgeS003G006082F00AtanRatio_exact q11EdgeS003G006082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F00AtanSeries.lo = N3.frac (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da5a71cf33a5a8f6
  have hBridge5 : q11EdgeS003G006082F00AtanSeries.hi = N3.frac (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8729147648a8e596
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G006082F00AtanSeries.lo) = N3.frac (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G006082F00AtanSeries.hi) = N3.frac (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G006082F00AtanShifted.lo = N3.frac (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5cf3921f011a91a
  have hBridge17 : q11EdgeS003G006082F00AtanShifted.hi = N3.frac (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efacafed08efad6c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G006082F00AtanSeries.lo) = q11EdgeS003G006082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G006082F00AtanSeries.hi) = q11EdgeS003G006082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G006082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8e5421453f7b8a76 : q11EdgeS003G006082F00AtanPositive.lo = N3.frac (4406820257319460125526337364146677950038006210317226107287353210483832181833865077691576990550343960447121797468333120935790244714703951033256613450098493886088093412981936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_deb5296b46ee7c58 : q11EdgeS003G006082F00AtanPositive.hi = N3.frac (4406820257322143641538618443232545100677003704569463966369213305205530418981037509842353079800557053106784984249702830807674512569542854286299137109301517004314592832402812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F00AtanPositive_exact : atanP q11EdgeS003G006082F00AtanMagnitude = q11EdgeS003G006082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082F00AtanMagnitude q11EdgeS003G006082F00AtanReduced q11EdgeS003G006082F00AtanShifted q11EdgeS003G006082F00AtanPositive
    q11EdgeS003G006082F00AtanReduced_exact q11EdgeS003G006082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F00AtanMagnitude = N3.frac (14548568464655023809429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (1 : Int) * 1114427229050000000000 < (14548568464655023809429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13434141235605023809428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082F00AtanShifted.lo = N3.frac (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5cf3921f011a91a
  have hBridge24 : q11EdgeS003G006082F00AtanShifted.hi = N3.frac (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efacafed08efad6c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11820300415671429259238119121952531616779749423535054089890208407915921355732431815581064179987697361234877099867504532324645516200769908803588112809957520447053 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4406820257319460125526337364146677950038006210317226107287353210483832181833865077691576990550343960447121797468333120935790244714703951033256613450098493886088093412981936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082F00AtanShifted.hi) = N3.frac (4406820257319460125526337364146677950038006210317226107287353210483832181833865077691576990550343960447121797468333120935790244714703951033256613450098493886088093412981936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11820300415530735735706498909276878235886276900619879217338936156508336800406191821131986733646493710969579560278416338465980394559565156056177648259952152537523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4406820257322143641538618443232545100677003704569463966369213305205530418981037509842353079800557053106784984249702830807674512569542854286299137109301517004314592832402812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082F00AtanShifted.lo) = N3.frac (4406820257322143641538618443232545100677003704569463966369213305205530418981037509842353079800557053106784984249702830807674512569542854286299137109301517004314592832402812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082F00AtanPositive.lo = N3.frac (4406820257319460125526337364146677950038006210317226107287353210483832181833865077691576990550343960447121797468333120935790244714703951033256613450098493886088093412981936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e5421453f7b8a76
  have hBridge46 : q11EdgeS003G006082F00AtanPositive.hi = N3.frac (4406820257322143641538618443232545100677003704569463966369213305205530418981037509842353079800557053106784984249702830807674512569542854286299137109301517004314592832402812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_deb5296b46ee7c58
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4406820257319460125526337364146677950038006210317226107287353210483832181833865077691576990550343960447121797468333120935790244714703951033256613450098493886088093412981936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4406820257319460125526337364146677950038006210317226107287353210483832181833865077691576990550343960447121797468333120935790244714703951033256613450098493886088093412981936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082F00AtanShifted.hi) = q11EdgeS003G006082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4406820257322143641538618443232545100677003704569463966369213305205530418981037509842353079800557053106784984249702830807674512569542854286299137109301517004314592832402812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4406820257322143641538618443232545100677003704569463966369213305205530418981037509842353079800557053106784984249702830807674512569542854286299137109301517004314592832402812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082F00AtanShifted.lo) = q11EdgeS003G006082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082F00AtanValue_exact : atanI q11EdgeS003G006082F00AtanArgument = q11EdgeS003G006082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082F00AtanArgument q11EdgeS003G006082F00AtanMagnitude q11EdgeS003G006082F00AtanPositive q11EdgeS003G006082F00AtanValue
    q11EdgeS003G006082F00AtanMagnitude_exact q11EdgeS003G006082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F00AtanArgument = N3.frac (14548568464655023809429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (0 : Int) * 1114427229050000000000 ≤ (14548568464655023809429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14548568464655023809429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082F00AtanPositive.lo = N3.frac (4406820257319460125526337364146677950038006210317226107287353210483832181833865077691576990550343960447121797468333120935790244714703951033256613450098493886088093412981936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e5421453f7b8a76
  have hBridge10 : q11EdgeS003G006082F00AtanPositive.hi = N3.frac (4406820257322143641538618443232545100677003704569463966369213305205530418981037509842353079800557053106784984249702830807674512569542854286299137109301517004314592832402812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_deb5296b46ee7c58
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1643049867742 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4406820257319460125526337364146677950038006210317226107287353210483832181833865077691576990550343960447121797468333120935790244714703951033256613450098493886088093412981936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2241493909115069662462326969062022941423620950271511796073002921481600919607481783449112058195734289198655962759939607922956022080060626567419112944732616640112748749737951232 rfl
  have hInt13 : (4406820257319460125526337364146677950038006210317226107287353210483832181833865077691576990550343960447121797468333120935790244714703951033256613450098493886088093412981936807 : Int) * 1099511627776 < ((1643049867742 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 707503689538564548232555628809961134808351869008685272772494272036206017573489523045225967980672765978577850970579260049247804342127524034324557560536221759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G006082F00AtanPositive.lo) = N3.frac (1643049867742) 1099511627776 := root129_rdn_cert (1643049867742 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1643049867744 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4406820257322143641538618443232545100677003704569463966369213305205530418981037509842353079800557053106784984249702830807674512569542854286299137109301517004314592832402812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2243053369287565124315025246761172315254900500820612308579480160721025332279245030156026897112714907908758081125748505310666389661239289042983274020841449145878453218101428223 rfl
  have hInt17 : (4406820257322143641538618443232545100677003704569463966369213305205530418981037509842353079800557053106784984249702830807674512569542854286299137109301517004314592832402812249 : Int) * 1099511627776 ≤ (1643049867744 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 705944229366069086379857351110811760977072318459584760266017032796781604901726276338311129063692147268475732604770362661537436760948861558760396484427389254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G006082F00AtanPositive.hi) = N3.frac (1643049867744) 1099511627776 := root129_rup_cert (1643049867744 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082F00AtanValue.lo = N3.frac (821524933871) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G006082F00AtanValue.hi = N3.frac (51345308367) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643049867742 : Int) * 549755813888 = (821524933871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082F00AtanPositive.lo) = q11EdgeS003G006082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643049867744 : Int) * 34359738368 = (51345308367 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082F00AtanPositive.hi) = q11EdgeS003G006082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082F00 : EV := ⟨⟨((278923291525 : Rat) / 549755813888), ((278923291527 : Rat) / 549755813888)⟩, ⟨((1167188121791 : Rat) / 1099511627776), ((18237314403 : Rat) / 17179869184)⟩, ⟨((821524933871 : Rat) / 549755813888), ((51345308367 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G006082F00AtU_exact : edge q11EdgeS003G006082F00U q11EdgeS003G006082Y = q11EdgeS003G006082F00 := by
  refine q11Edge082_exact q11EdgeS003G006082F00U q11EdgeS003G006082Y q11EdgeS003G006082F00LogArgument q11EdgeS003G006082F00AtanArgument q11EdgeS003G006082F00LogValue q11EdgeS003G006082F00AtanValue q11EdgeS003G006082F00
    q11EdgeS003G006082F00LogArgument_exact q11EdgeS003G006082F00AtanArgument_exact q11EdgeS003G006082F00LogValue_exact q11EdgeS003G006082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F00U = N3.frac (14548568464655023809429) (5047365536463761605000) := rfl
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
  have hInt18 : (0 : Int) * 5047365536463761605000 ≤ (14548568464655023809429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14548568464655023809429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082F00LogValue.lo = N3.frac (1167188121791) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G006082F00LogValue.hi = N3.frac (18237314403) (8589934592) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1167188121791 : Int) * (1099511627776 : Int) = (1167188121791 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.lo) = N3.frac (1167188121791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (18237314403 : Int) * (17179869184 : Int) = (18237314403 : Int) * 2 * 8589934592 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.hi) = N3.frac (18237314403) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082F00AtanValue.lo = N3.frac (821524933871) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G006082F00AtanValue.hi = N3.frac (51345308367) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1167188121791 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (67676494015 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.lo) - (1 : Rat)) = N3.frac (67676494015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1109927419395550801029912068096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14548568464655023809429 : Int) * (67676494015 : Int) * (1109927419395550801029912068096000 : Int) = (196919221325008691575700843813487 : Int) * 5047365536463761605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.lo) - (1 : Rat))) = N3.frac (196919221325008691575700843813487) (1109927419395550801029912068096000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4335653982013870316523094016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (821524933871 : Int) * (4335653982013870316523094016 : Int) = (1430515243202098468988359375 : Int) * 1009473107292752321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082F00AtanValue.lo) = N3.frac (1430515243202098468988359375) (4335653982013870316523094016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1109927419395550801029912068096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4335653982013870316523094016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1109927419395550801029912068096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((196919221325008691575700843813487 : Int) * 4335653982013870316523094016 + (1430515243202098468988359375 : Int) * 1109927419395550801029912068096000) * (1109927419395550801029912068096000 : Int) = (563131123584745899636720843813487 : Int) * 1109927419395550801029912068096000 * 4335653982013870316523094016 := rfl
  have hBridge57 : ((q11EdgeS003G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F00AtanValue.lo)) = N3.frac (563131123584745899636720843813487) (1109927419395550801029912068096000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((18237314403 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (1057445219 : Int) * 17179869184 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.hi) - (1 : Rat)) = N3.frac (1057445219) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86713079640277406330461880320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14548568464655023809429 : Int) * (1057445219 : Int) * (86713079640277406330461880320000 : Int) = (15384314166243625411611863169951 : Int) * 5047365536463761605000 * 17179869184 := rfl
  have hBridge67 : (q11EdgeS003G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.hi) - (1 : Rat))) = N3.frac (15384314166243625411611863169951) (86713079640277406330461880320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270978373875866894782693376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (51345308367 : Int) * (270978373875866894782693376 : Int) = (89407202700239985095859375 : Int) * 1009473107292752321 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082F00AtanValue.hi) = N3.frac (89407202700239985095859375) (270978373875866894782693376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86713079640277406330461880320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270978373875866894782693376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86713079640277406330461880320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15384314166243625411611863169951 : Int) * 270978373875866894782693376 + (89407202700239985095859375 : Int) * 86713079640277406330461880320000) * (86713079640277406330461880320000 : Int) = (43994619030320420642286863169951 : Int) * 86713079640277406330461880320000 * 270978373875866894782693376 := rfl
  have hBridge77 : ((q11EdgeS003G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F00AtanValue.hi)) = N3.frac (43994619030320420642286863169951) (86713079640277406330461880320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1109927419395550801029912068096000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (557846583050 : Int) * 1109927419395550801029912068096000 ≤ (563131123584745899636720843813487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 679477665685594014962831339814912 rfl
  have hInt80 : (563131123584745899636720843813487 : Int) * 1099511627776 < ((557846583050 : Int)+1) * 1109927419395550801029912068096000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430449753709956786067080728281087 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F00AtanValue.lo))) = N3.frac (557846583050) 1099511627776 := root129_rdn_cert (557846583050 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86713079640277406330461880320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((557846583054 : Int)-1) * 86713079640277406330461880320000 < (43994619030320420642286863169951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81178884768429059352381123198975 rfl
  have hInt84 : (43994619030320420642286863169951 : Int) * 1099511627776 ≤ (557846583054 : Int) * 86713079640277406330461880320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5534194871848346978080757121024 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F00AtanValue.hi))) = N3.frac (557846583054) 1099511627776 := root129_rup_cert (557846583054 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082F00.g.lo = N3.frac (278923291525) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (557846583050 : Int) * 549755813888 = (278923291525 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F00AtanValue.lo))) = q11EdgeS003G006082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082F00.g.hi = N3.frac (278923291527) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (557846583054 : Int) * 549755813888 = (278923291527 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F00AtanValue.hi))) = q11EdgeS003G006082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082F00.l.lo = N3.frac (1167188121791) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1167188121791 : Int) * 1099511627776 = (1167188121791 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.lo) = q11EdgeS003G006082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082F00.l.hi = N3.frac (18237314403) (17179869184) := rfl
  have hInt102 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (18237314403 : Int) * 17179869184 = (18237314403 : Int) * 17179869184 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F00LogValue.hi) = q11EdgeS003G006082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082F00.a.lo = N3.frac (821524933871) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (821524933871 : Int) * 549755813888 = (821524933871 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G006082F00AtanValue.lo = q11EdgeS003G006082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082F00.a.hi = N3.frac (51345308367) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (51345308367 : Int) * 34359738368 = (51345308367 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G006082F00AtanValue.hi = q11EdgeS003G006082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082F00_exact : edge (q11EdgeS003G006082X + frequencyEdge 0) q11EdgeS003G006082Y = q11EdgeS003G006082F00 := by
  rw [q11EdgeS003G006082F00U_exact]
  exact q11EdgeS003G006082F00AtU_exact

end Li2Lean.P0.Q11Data
end
