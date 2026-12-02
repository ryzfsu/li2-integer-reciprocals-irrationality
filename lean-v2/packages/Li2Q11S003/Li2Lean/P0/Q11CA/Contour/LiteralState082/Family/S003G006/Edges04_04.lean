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
def q11EdgeS003G006082P04U : Rat := ((8239361544075321803179 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082P04LogArgument : Rat := ((69129026702835332236983752470786136014506041 : Rat) / 25475898858682115980209165386272176025000000)
def q11EdgeS003G006082P04AtanArgument : Rat := ((8239361544075321803179 : Rat) / 1114427229050000000000)
theorem q11EdgeS003G006082P04U_exact : q11EdgeS003G006082X - pinnedEdge 4 = q11EdgeS003G006082P04U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 32 - (24 : Int) * 5047365536463761605000) * (5047365536463761605000 : Int) = (8239361544075321803179 : Int) * 5047365536463761605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G006082X - pinnedEdge 4) = N3.frac (8239361544075321803179) (5047365536463761605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082P04U = N3.frac (8239361544075321803179) (5047365536463761605000) := rfl
  have hInt9 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8239361544075321803179 : Int) * 5047365536463761605000 = (8239361544075321803179 : Int) * 5047365536463761605000 := rfl
  have hBridge12 : (q11EdgeS003G006082X - pinnedEdge 4) = q11EdgeS003G006082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082P04LogArgument_exact : q11EdgeS003G006082P04U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082P04LogArgument := by
  have hBridge1 : q11EdgeS003G006082P04U = N3.frac (8239361544075321803179) (5047365536463761605000) := rfl
  have hInt2 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8239361544075321803179 : Int) * (8239361544075321803179 : Int) * (25475898858682115980209165386272176025000000 : Int) = (67887078653987271073081252470786136014506041 : Int) * 5047365536463761605000 * 5047365536463761605000 := rfl
  have hBridge6 : (q11EdgeS003G006082P04U * q11EdgeS003G006082P04U) = N3.frac (67887078653987271073081252470786136014506041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04U ^ 2) = (q11EdgeS003G006082P04U * q11EdgeS003G006082P04U) := pow_two q11EdgeS003G006082P04U
  have hBridge8 : (q11EdgeS003G006082P04U ^ 2) = N3.frac (67887078653987271073081252470786136014506041) (25475898858682115980209165386272176025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((67887078653987271073081252470786136014506041 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 25475898858682115980209165386272176025000000) * (25475898858682115980209165386272176025000000 : Int) = (69129026702835332236983752470786136014506041 : Int) * 25475898858682115980209165386272176025000000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082P04U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (69129026702835332236983752470786136014506041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082P04LogArgument = N3.frac (69129026702835332236983752470786136014506041) (25475898858682115980209165386272176025000000) := rfl
  have hInt23 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69129026702835332236983752470786136014506041 : Int) * 25475898858682115980209165386272176025000000 = (69129026702835332236983752470786136014506041 : Int) * 25475898858682115980209165386272176025000000 := rfl
  have hBridge26 : ((q11EdgeS003G006082P04U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082P04AtanArgument_exact : q11EdgeS003G006082P04U / q11EdgeS003G006082Y = q11EdgeS003G006082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G006082P04U = N3.frac (8239361544075321803179) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8239361544075321803179 : Int) * 1009473107292752321 * (1114427229050000000000 : Int) = (8239361544075321803179 : Int) * 5047365536463761605000 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082P04U / q11EdgeS003G006082Y) = N3.frac (8239361544075321803179) (1114427229050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082P04AtanArgument = N3.frac (8239361544075321803179) (1114427229050000000000) := rfl
  have hInt10 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8239361544075321803179 : Int) * 1114427229050000000000 = (8239361544075321803179 : Int) * 1114427229050000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082P04U / q11EdgeS003G006082Y) = q11EdgeS003G006082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082P04LogK : Int := 2
def q11EdgeS003G006082P04LogDown : Rat := ((372941545155 : Rat) / 549755813888)
def q11EdgeS003G006082P04LogUp : Rat := ((745883090311 : Rat) / 1099511627776)
def q11EdgeS003G006082P04LogY : Rat := ((-176814268733 : Rat) / 922697359043)
theorem q11EdgeS003G006082P04LogK_exact : logRed q11EdgeS003G006082P04LogArgument = q11EdgeS003G006082P04LogK := by
  have hBridge1 : q11EdgeS003G006082P04LogArgument = N3.frac (69129026702835332236983752470786136014506041) (25475898858682115980209165386272176025000000) := rfl
  have hInt2 : (25475898858682115980209165386272176025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1482085507419042022891217698265558774728439 : Int) * 69129026702835332236983752470786136014506041 + (4021649213893773329975278751922930388901780 : Int) * 25475898858682115980209165386272176025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082P04LogArgument.num = (69129026702835332236983752470786136014506041 : Int) ∧ q11EdgeS003G006082P04LogArgument.den = (25475898858682115980209165386272176025000000 : Nat) := N3.canonical hInt2 (-1482085507419042022891217698265558774728439) (4021649213893773329975278751922930388901780) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69129026702835332236983752470786136014506041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69129026702835332236983752470786136014506041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69129026702835332236983752470786136014506041 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (69129026702835332236983752470786136014506041 : Int) * 1 * (50951797717364231960418330772544352050000000 : Int) = (69129026702835332236983752470786136014506041 : Int) * 25475898858682115980209165386272176025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082P04LogArgument / pow2z (1 : Int)) = N3.frac (69129026702835332236983752470786136014506041) (50951797717364231960418330772544352050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50951797717364231960418330772544352050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50951797717364231960418330772544352049999999 rfl
  have hInt41 : (4 : Int) * 50951797717364231960418330772544352050000000 < (69129026702835332236983752470786136014506041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3579889239049068869277934322180999843518122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G006082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G006082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69129026702835332236983752470786136014506041 : Int) - (Nat.log2 25475898858682115980209165386272176025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G006082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G006082P04LogDown_exact : rdn (q11EdgeS003G006082P04LogArgument / pow2z q11EdgeS003G006082P04LogK) = q11EdgeS003G006082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P04LogArgument = N3.frac (69129026702835332236983752470786136014506041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101903595434728463920836661545088704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69129026702835332236983752470786136014506041 : Int) * 1 * (101903595434728463920836661545088704100000000 : Int) = (69129026702835332236983752470786136014506041 : Int) * 25475898858682115980209165386272176025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P04LogArgument / pow2z q11EdgeS003G006082P04LogK) = N3.frac (69129026702835332236983752470786136014506041) (101903595434728463920836661545088704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101903595434728463920836661545088704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (745883090310 : Int) * 101903595434728463920836661545088704100000000 ≤ (69129026702835332236983752470786136014506041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49771817378784753624424278501707017495394816 rfl
  have hInt18 : (69129026702835332236983752470786136014506041 : Int) * 1099511627776 < ((745883090310 : Int)+1) * 101903595434728463920836661545088704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52131778055943710296412383043381686604605183 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082P04LogArgument / pow2z q11EdgeS003G006082P04LogK)) = N3.frac (745883090310) 1099511627776 := root129_rdn_cert (745883090310 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P04LogDown = N3.frac (372941545155) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (745883090310 : Int) * 549755813888 = (372941545155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082P04LogArgument / pow2z q11EdgeS003G006082P04LogK)) = q11EdgeS003G006082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P04LogUp_exact : rup (q11EdgeS003G006082P04LogArgument / pow2z q11EdgeS003G006082P04LogK) = q11EdgeS003G006082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P04LogArgument = N3.frac (69129026702835332236983752470786136014506041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101903595434728463920836661545088704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69129026702835332236983752470786136014506041 : Int) * 1 * (101903595434728463920836661545088704100000000 : Int) = (69129026702835332236983752470786136014506041 : Int) * 25475898858682115980209165386272176025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P04LogArgument / pow2z q11EdgeS003G006082P04LogK) = N3.frac (69129026702835332236983752470786136014506041) (101903595434728463920836661545088704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101903595434728463920836661545088704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((745883090311 : Int)-1) * 101903595434728463920836661545088704100000000 < (69129026702835332236983752470786136014506041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49771817378784753624424278501707017495394815 rfl
  have hInt18 : (69129026702835332236983752470786136014506041 : Int) * 1099511627776 ≤ (745883090311 : Int) * 101903595434728463920836661545088704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52131778055943710296412383043381686604605184 rfl
  have hBridge19 : (rup (q11EdgeS003G006082P04LogArgument / pow2z q11EdgeS003G006082P04LogK)) = N3.frac (745883090311) 1099511627776 := root129_rup_cert (745883090311 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P04LogUp = N3.frac (745883090311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (745883090311 : Int) * 1099511627776 = (745883090311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082P04LogArgument / pow2z q11EdgeS003G006082P04LogK)) = q11EdgeS003G006082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P04LogY_exact : logCoordinate q11EdgeS003G006082P04LogDown = q11EdgeS003G006082P04LogY := by
  have hBridge1 : q11EdgeS003G006082P04LogDown = N3.frac (372941545155) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((372941545155 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-176814268733 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082P04LogDown - (1 : Rat)) = N3.frac (-176814268733) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((372941545155 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (922697359043 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082P04LogDown + (1 : Rat)) = N3.frac (922697359043) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-176814268733 : Int) * 549755813888 * (922697359043 : Int) = (-176814268733 : Int) * 549755813888 * (922697359043 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082P04LogDown - (1 : Rat)) / (q11EdgeS003G006082P04LogDown + (1 : Rat))) = N3.frac (-176814268733) (922697359043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082P04LogDown = ((q11EdgeS003G006082P04LogDown - (1 : Rat)) / (q11EdgeS003G006082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082P04LogDown = N3.frac (-176814268733) (922697359043) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt23 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-176814268733 : Int) * 922697359043 = (-176814268733 : Int) * 922697359043 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082P04LogDown = q11EdgeS003G006082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082P04LogH0 : Rat := ((1569272945137225702870524857962618229304985001044313130915565272919852807149607652962496932488877060791435884172561307270732 : Rat) / 1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785)
def q11EdgeS003G006082P04LogH1 : Rat := ((620545610482620409915658970360948329411632659800317173509130261939052580914485241872457025680726723 : Rat) / 1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465)
def q11EdgeS003G006082P04LogH2 : Rat := ((439197415401750674578629121864878963475277853637757165370799785520219426912 : Rat) / 2138252085906381524770052942918147086795669791405380257671871131187847194785)
def q11EdgeS003G006082P04LogH3 : Rat := ((73869383775106061748511399397084944623685122613919 : Rat) / 502308289025542503210080844024181155361259291265093)
def q11EdgeS003G006082P04LogH4 : Rat := ((9646444150882465265461940 : Rat) / 84285671222107758533709051)
def q11EdgeS003G006082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P04LogP1 : Rat := ((31263285627585541425289 : Rat) / 851370416384926853875849)
def q11EdgeS003G006082P04LogP2 : Rat := ((977393028231996680779844234803135473568733521 : Rat) / 724831585895443727575874233801127208313505470801)
def q11EdgeS003G006082P04LogP3 : Rat := ((30556517412027691158554706569437825570625262607191994880192971412569 : Rat) / 617100169092750800799438078764256013505243807043399785763887772348585049)
def q11EdgeS003G006082P04LogP4 : Rat := ((955297131636512660680545175938024076202209641902618926365319626973209688122038683909057441 : Rat) / 525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601)
def q11EdgeS003G006082P04LogP5 : Rat := ((29865727085565479297090553113835794395344797328444802594185906229098324151400823618394073375081203751059711025449 : Rat) / 447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249)
def q11EdgeS003G006082P04LogP6 : Rat := ((933700756351551468481071454887417510099282926143752145779952965150903266810298677033834136656602537149679044461202469259508875211179761 : Rat) / 380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401)
theorem q11EdgeS003G006082P04LogH6_exact : hsum (q11EdgeS003G006082P04LogY ^ 2) 6 0 = q11EdgeS003G006082P04LogH6 := by
  have hBridge1 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt2 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge6 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge8 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082P04LogH5_exact : hsum (q11EdgeS003G006082P04LogY ^ 2) 5 1 = q11EdgeS003G006082P04LogH5 := by
  have hBridge1 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt2 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge6 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge8 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31263285627585541425289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 851370416384926853875849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH6)) = q11EdgeS003G006082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 5 0 q11EdgeS003G006082P04LogH6 q11EdgeS003G006082P04LogH5 q11EdgeS003G006082P04LogH6_exact hBridge32
theorem q11EdgeS003G006082P04LogH4_exact : hsum (q11EdgeS003G006082P04LogY ^ 2) 4 2 = q11EdgeS003G006082P04LogH4 := by
  have hBridge1 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt2 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge6 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge8 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P04LogH4 = N3.frac (9646444150882465265461940) (84285671222107758533709051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9365074580234195392634339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31263285627585541425289 : Int) * (1 : Int) * (9365074580234195392634339 : Int) = (31263285627585541425289 : Int) * 851370416384926853875849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH5) = N3.frac (31263285627585541425289) (9365074580234195392634339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9365074580234195392634339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84285671222107758533709051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9365074580234195392634339 + (31263285627585541425289 : Int) * 9) * (84285671222107758533709051 : Int) = (9646444150882465265461940 : Int) * 9 * 9365074580234195392634339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH5)) = N3.frac (9646444150882465265461940) (84285671222107758533709051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84285671222107758533709051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84285671222107758533709051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9646444150882465265461940 : Int) * 84285671222107758533709051 = (9646444150882465265461940 : Int) * 84285671222107758533709051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH5)) = q11EdgeS003G006082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 4 1 q11EdgeS003G006082P04LogH5 q11EdgeS003G006082P04LogH4 q11EdgeS003G006082P04LogH5_exact hBridge32
theorem q11EdgeS003G006082P04LogH3_exact : hsum (q11EdgeS003G006082P04LogY ^ 2) 3 3 = q11EdgeS003G006082P04LogH3 := by
  have hBridge1 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt2 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge6 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge8 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P04LogH3 = N3.frac (73869383775106061748511399397084944623685122613919) (502308289025542503210080844024181155361259291265093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P04LogH4 = N3.frac (9646444150882465265461940) (84285671222107758533709051) := rfl
  have hInt19 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84285671222107758533709051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71758327003648929030011549146311593623037041609299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31263285627585541425289 : Int) * (9646444150882465265461940 : Int) * (71758327003648929030011549146311593623037041609299 : Int) = (301579538779590388357121464396193000092583000660 : Int) * 851370416384926853875849 * 84285671222107758533709051 := rfl
  have hBridge23 : ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH4) = N3.frac (301579538779590388357121464396193000092583000660) (71758327003648929030011549146311593623037041609299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71758327003648929030011549146311593623037041609299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502308289025542503210080844024181155361259291265093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71758327003648929030011549146311593623037041609299 + (301579538779590388357121464396193000092583000660 : Int) * 7) * (502308289025542503210080844024181155361259291265093 : Int) = (73869383775106061748511399397084944623685122613919 : Int) * 7 * 71758327003648929030011549146311593623037041609299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH4)) = N3.frac (73869383775106061748511399397084944623685122613919) (502308289025542503210080844024181155361259291265093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502308289025542503210080844024181155361259291265093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502308289025542503210080844024181155361259291265093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73869383775106061748511399397084944623685122613919 : Int) * 502308289025542503210080844024181155361259291265093 = (73869383775106061748511399397084944623685122613919 : Int) * 502308289025542503210080844024181155361259291265093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH4)) = q11EdgeS003G006082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 3 2 q11EdgeS003G006082P04LogH4 q11EdgeS003G006082P04LogH3 q11EdgeS003G006082P04LogH4_exact hBridge32
theorem q11EdgeS003G006082P04LogH2_exact : hsum (q11EdgeS003G006082P04LogY ^ 2) 2 4 = q11EdgeS003G006082P04LogH2 := by
  have hBridge1 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt2 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge6 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge8 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P04LogH2 = N3.frac (439197415401750674578629121864878963475277853637757165370799785520219426912) (2138252085906381524770052942918147086795669791405380257671871131187847194785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P04LogH3 = N3.frac (73869383775106061748511399397084944623685122613919) (502308289025542503210080844024181155361259291265093) := rfl
  have hInt19 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502308289025542503210080844024181155361259291265093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (427650417181276304954010588583629417359133958281076051534374226237569438957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31263285627585541425289 : Int) * (73869383775106061748511399397084944623685122613919 : Int) * (427650417181276304954010588583629417359133958281076051534374226237569438957 : Int) = (2309399644094873924923706656249909223228779071336222767285111856529997591 : Int) * 851370416384926853875849 * 502308289025542503210080844024181155361259291265093 := rfl
  have hBridge23 : ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH3) = N3.frac (2309399644094873924923706656249909223228779071336222767285111856529997591) (427650417181276304954010588583629417359133958281076051534374226237569438957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (427650417181276304954010588583629417359133958281076051534374226237569438957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2138252085906381524770052942918147086795669791405380257671871131187847194785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 427650417181276304954010588583629417359133958281076051534374226237569438957 + (2309399644094873924923706656249909223228779071336222767285111856529997591 : Int) * 5) * (2138252085906381524770052942918147086795669791405380257671871131187847194785 : Int) = (439197415401750674578629121864878963475277853637757165370799785520219426912 : Int) * 5 * 427650417181276304954010588583629417359133958281076051534374226237569438957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH3)) = N3.frac (439197415401750674578629121864878963475277853637757165370799785520219426912) (2138252085906381524770052942918147086795669791405380257671871131187847194785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2138252085906381524770052942918147086795669791405380257671871131187847194785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2138252085906381524770052942918147086795669791405380257671871131187847194785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (439197415401750674578629121864878963475277853637757165370799785520219426912 : Int) * 2138252085906381524770052942918147086795669791405380257671871131187847194785 = (439197415401750674578629121864878963475277853637757165370799785520219426912 : Int) * 2138252085906381524770052942918147086795669791405380257671871131187847194785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH3)) = q11EdgeS003G006082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 2 3 q11EdgeS003G006082P04LogH3 q11EdgeS003G006082P04LogH2 q11EdgeS003G006082P04LogH3_exact hBridge32
theorem q11EdgeS003G006082P04LogH1_exact : hsum (q11EdgeS003G006082P04LogY ^ 2) 1 5 = q11EdgeS003G006082P04LogH1 := by
  have hBridge1 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt2 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge6 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge8 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P04LogH1 = N3.frac (620545610482620409915658970360948329411632659800317173509130261939052580914485241872457025680726723) (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P04LogH2 = N3.frac (439197415401750674578629121864878963475277853637757165370799785520219426912) (2138252085906381524770052942918147086795669791405380257671871131187847194785) := rfl
  have hInt19 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2138252085906381524770052942918147086795669791405380257671871131187847194785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31263285627585541425289 : Int) * (439197415401750674578629121864878963475277853637757165370799785520219426912 : Int) * (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 : Int) = (13730754244602268575789196197500489650427795793409490419787536124265449307859471381386079243977568 : Int) * 851370416384926853875849 * 2138252085906381524770052942918147086795669791405380257671871131187847194785 := rfl
  have hBridge23 : ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH2) = N3.frac (13730754244602268575789196197500489650427795793409490419787536124265449307859471381386079243977568) (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 + (13730754244602268575789196197500489650427795793409490419787536124265449307859471381386079243977568 : Int) * 3) * (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 : Int) = (620545610482620409915658970360948329411632659800317173509130261939052580914485241872457025680726723 : Int) * 3 * 1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH2)) = N3.frac (620545610482620409915658970360948329411632659800317173509130261939052580914485241872457025680726723) (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (620545610482620409915658970360948329411632659800317173509130261939052580914485241872457025680726723 : Int) * 1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 = (620545610482620409915658970360948329411632659800317173509130261939052580914485241872457025680726723 : Int) * 1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH2)) = q11EdgeS003G006082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 1 4 q11EdgeS003G006082P04LogH2 q11EdgeS003G006082P04LogH1 q11EdgeS003G006082P04LogH2_exact hBridge32
theorem q11EdgeS003G006082P04LogH0_exact : hsum (q11EdgeS003G006082P04LogY ^ 2) 0 6 = q11EdgeS003G006082P04LogH0 := by
  have hBridge1 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt2 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge6 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge8 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P04LogH0 = N3.frac (1569272945137225702870524857962618229304985001044313130915565272919852807149607652962496932488877060791435884172561307270732) (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P04LogH1 = N3.frac (620545610482620409915658970360948329411632659800317173509130261939052580914485241872457025680726723) (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465) := rfl
  have hInt19 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31263285627585541425289 : Int) * (620545610482620409915658970360948329411632659800317173509130261939052580914485241872457025680726723 : Int) * (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 : Int) = (19400294665462602355831895544304631290769164591328407447005237043260727750131635735413785985691188040050204721842730297947 : Int) * 851370416384926853875849 * 1820444568714054424019609322490343519283614592020723049268028177444361394819877311473212839310247465 := rfl
  have hBridge23 : ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH1) = N3.frac (19400294665462602355831895544304631290769164591328407447005237043260727750131635735413785985691188040050204721842730297947) (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 + (19400294665462602355831895544304631290769164591328407447005237043260727750131635735413785985691188040050204721842730297947 : Int) * 1) * (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 : Int) = (1569272945137225702870524857962618229304985001044313130915565272919852807149607652962496932488877060791435884172561307270732 : Int) * 1 * 1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH1)) = N3.frac (1569272945137225702870524857962618229304985001044313130915565272919852807149607652962496932488877060791435884172561307270732) (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1569272945137225702870524857962618229304985001044313130915565272919852807149607652962496932488877060791435884172561307270732 : Int) * 1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 = (1569272945137225702870524857962618229304985001044313130915565272919852807149607652962496932488877060791435884172561307270732 : Int) * 1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P04LogY ^ 2) * q11EdgeS003G006082P04LogH1)) = q11EdgeS003G006082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 0 5 q11EdgeS003G006082P04LogH1 q11EdgeS003G006082P04LogH0 q11EdgeS003G006082P04LogH1_exact hBridge32
theorem q11EdgeS003G006082P04LogP0_exact : (q11EdgeS003G006082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P04LogP0 := by
  have hBridge1 : q11EdgeS003G006082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082P04LogP1_exact : (q11EdgeS003G006082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P04LogP1 := by
  have hBridge1 : q11EdgeS003G006082P04LogP1 = N3.frac (31263285627585541425289) (851370416384926853875849) := rfl
  have hBridge2 : q11EdgeS003G006082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt4 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge8 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge10 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31263285627585541425289 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 1 * 851370416384926853875849 := rfl
  have hBridge15 : (q11EdgeS003G006082P04LogP0 * (q11EdgeS003G006082P04LogY ^ 2)) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31263285627585541425289 : Int) * 851370416384926853875849 = (31263285627585541425289 : Int) * 851370416384926853875849 := rfl
  have hBridge19 : (q11EdgeS003G006082P04LogP0 * (q11EdgeS003G006082P04LogY ^ 2)) = q11EdgeS003G006082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 0 q11EdgeS003G006082P04LogP0 q11EdgeS003G006082P04LogP1 q11EdgeS003G006082P04LogP0_exact hBridge19
theorem q11EdgeS003G006082P04LogP2_exact : (q11EdgeS003G006082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P04LogP2 := by
  have hBridge1 : q11EdgeS003G006082P04LogP2 = N3.frac (977393028231996680779844234803135473568733521) (724831585895443727575874233801127208313505470801) := rfl
  have hBridge2 : q11EdgeS003G006082P04LogP1 = N3.frac (31263285627585541425289) (851370416384926853875849) := rfl
  have hBridge3 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt4 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge8 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge10 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge9.trans hBridge8
  have hInt11 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (724831585895443727575874233801127208313505470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31263285627585541425289 : Int) * (31263285627585541425289 : Int) * (724831585895443727575874233801127208313505470801 : Int) = (977393028231996680779844234803135473568733521 : Int) * 851370416384926853875849 * 851370416384926853875849 := rfl
  have hBridge15 : (q11EdgeS003G006082P04LogP1 * (q11EdgeS003G006082P04LogY ^ 2)) = N3.frac (977393028231996680779844234803135473568733521) (724831585895443727575874233801127208313505470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (724831585895443727575874233801127208313505470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (724831585895443727575874233801127208313505470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (977393028231996680779844234803135473568733521 : Int) * 724831585895443727575874233801127208313505470801 = (977393028231996680779844234803135473568733521 : Int) * 724831585895443727575874233801127208313505470801 := rfl
  have hBridge19 : (q11EdgeS003G006082P04LogP1 * (q11EdgeS003G006082P04LogY ^ 2)) = q11EdgeS003G006082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 1 q11EdgeS003G006082P04LogP1 q11EdgeS003G006082P04LogP2 q11EdgeS003G006082P04LogP1_exact hBridge19
theorem q11EdgeS003G006082P04LogP3_exact : (q11EdgeS003G006082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P04LogP3 := by
  have hBridge1 : q11EdgeS003G006082P04LogP3 = N3.frac (30556517412027691158554706569437825570625262607191994880192971412569) (617100169092750800799438078764256013505243807043399785763887772348585049) := rfl
  have hBridge2 : q11EdgeS003G006082P04LogP2 = N3.frac (977393028231996680779844234803135473568733521) (724831585895443727575874233801127208313505470801) := rfl
  have hBridge3 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt4 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge8 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge10 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge9.trans hBridge8
  have hInt11 : (724831585895443727575874233801127208313505470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (617100169092750800799438078764256013505243807043399785763887772348585049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (977393028231996680779844234803135473568733521 : Int) * (31263285627585541425289 : Int) * (617100169092750800799438078764256013505243807043399785763887772348585049 : Int) = (30556517412027691158554706569437825570625262607191994880192971412569 : Int) * 724831585895443727575874233801127208313505470801 * 851370416384926853875849 := rfl
  have hBridge15 : (q11EdgeS003G006082P04LogP2 * (q11EdgeS003G006082P04LogY ^ 2)) = N3.frac (30556517412027691158554706569437825570625262607191994880192971412569) (617100169092750800799438078764256013505243807043399785763887772348585049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (617100169092750800799438078764256013505243807043399785763887772348585049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (617100169092750800799438078764256013505243807043399785763887772348585049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30556517412027691158554706569437825570625262607191994880192971412569 : Int) * 617100169092750800799438078764256013505243807043399785763887772348585049 = (30556517412027691158554706569437825570625262607191994880192971412569 : Int) * 617100169092750800799438078764256013505243807043399785763887772348585049 := rfl
  have hBridge19 : (q11EdgeS003G006082P04LogP2 * (q11EdgeS003G006082P04LogY ^ 2)) = q11EdgeS003G006082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 2 q11EdgeS003G006082P04LogP2 q11EdgeS003G006082P04LogP3 q11EdgeS003G006082P04LogP2_exact hBridge19
theorem q11EdgeS003G006082P04LogP4_exact : (q11EdgeS003G006082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P04LogP4 := by
  have hBridge1 : q11EdgeS003G006082P04LogP4 = N3.frac (955297131636512660680545175938024076202209641902618926365319626973209688122038683909057441) (525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601) := rfl
  have hBridge2 : q11EdgeS003G006082P04LogP3 = N3.frac (30556517412027691158554706569437825570625262607191994880192971412569) (617100169092750800799438078764256013505243807043399785763887772348585049) := rfl
  have hBridge3 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt4 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge8 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge10 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge9.trans hBridge8
  have hInt11 : (617100169092750800799438078764256013505243807043399785763887772348585049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30556517412027691158554706569437825570625262607191994880192971412569 : Int) * (31263285627585541425289 : Int) * (525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601 : Int) = (955297131636512660680545175938024076202209641902618926365319626973209688122038683909057441 : Int) * 617100169092750800799438078764256013505243807043399785763887772348585049 * 851370416384926853875849 := rfl
  have hBridge15 : (q11EdgeS003G006082P04LogP3 * (q11EdgeS003G006082P04LogY ^ 2)) = N3.frac (955297131636512660680545175938024076202209641902618926365319626973209688122038683909057441) (525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (955297131636512660680545175938024076202209641902618926365319626973209688122038683909057441 : Int) * 525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601 = (955297131636512660680545175938024076202209641902618926365319626973209688122038683909057441 : Int) * 525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601 := rfl
  have hBridge19 : (q11EdgeS003G006082P04LogP3 * (q11EdgeS003G006082P04LogY ^ 2)) = q11EdgeS003G006082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 3 q11EdgeS003G006082P04LogP3 q11EdgeS003G006082P04LogP4 q11EdgeS003G006082P04LogP3_exact hBridge19
theorem q11EdgeS003G006082P04LogP5_exact : (q11EdgeS003G006082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P04LogP5 := by
  have hBridge1 : q11EdgeS003G006082P04LogP5 = N3.frac (29865727085565479297090553113835794395344797328444802594185906229098324151400823618394073375081203751059711025449) (447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249) := rfl
  have hBridge2 : q11EdgeS003G006082P04LogP4 = N3.frac (955297131636512660680545175938024076202209641902618926365319626973209688122038683909057441) (525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601) := rfl
  have hBridge3 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt4 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge8 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge10 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge9.trans hBridge8
  have hInt11 : (525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (955297131636512660680545175938024076202209641902618926365319626973209688122038683909057441 : Int) * (31263285627585541425289 : Int) * (447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249 : Int) = (29865727085565479297090553113835794395344797328444802594185906229098324151400823618394073375081203751059711025449 : Int) * 525380827911704018476077726548439688104939276196456868475621407631850330395346987438156663581601 * 851370416384926853875849 := rfl
  have hBridge15 : (q11EdgeS003G006082P04LogP4 * (q11EdgeS003G006082P04LogY ^ 2)) = N3.frac (29865727085565479297090553113835794395344797328444802594185906229098324151400823618394073375081203751059711025449) (447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29865727085565479297090553113835794395344797328444802594185906229098324151400823618394073375081203751059711025449 : Int) * 447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249 = (29865727085565479297090553113835794395344797328444802594185906229098324151400823618394073375081203751059711025449 : Int) * 447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249 := rfl
  have hBridge19 : (q11EdgeS003G006082P04LogP4 * (q11EdgeS003G006082P04LogY ^ 2)) = q11EdgeS003G006082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 4 q11EdgeS003G006082P04LogP4 q11EdgeS003G006082P04LogP5 q11EdgeS003G006082P04LogP4_exact hBridge19
theorem q11EdgeS003G006082P04LogP6_exact : (q11EdgeS003G006082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P04LogP6 := by
  have hBridge1 : q11EdgeS003G006082P04LogP6 = N3.frac (933700756351551468481071454887417510099282926143752145779952965150903266810298677033834136656602537149679044461202469259508875211179761) (380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401) := rfl
  have hBridge2 : q11EdgeS003G006082P04LogP5 = N3.frac (29865727085565479297090553113835794395344797328444802594185906229098324151400823618394073375081203751059711025449) (447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249) := rfl
  have hBridge3 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hInt4 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge8 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge10 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge9.trans hBridge8
  have hInt11 : (447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29865727085565479297090553113835794395344797328444802594185906229098324151400823618394073375081203751059711025449 : Int) * (31263285627585541425289 : Int) * (380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401 : Int) = (933700756351551468481071454887417510099282926143752145779952965150903266810298677033834136656602537149679044461202469259508875211179761 : Int) * 447293694219845050653591042544967849354752045152376543569569995923980398095086873658609854690674133550183457272934654249 * 851370416384926853875849 := rfl
  have hBridge15 : (q11EdgeS003G006082P04LogP5 * (q11EdgeS003G006082P04LogY ^ 2)) = N3.frac (933700756351551468481071454887417510099282926143752145779952965150903266810298677033834136656602537149679044461202469259508875211179761) (380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (933700756351551468481071454887417510099282926143752145779952965150903266810298677033834136656602537149679044461202469259508875211179761 : Int) * 380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401 = (933700756351551468481071454887417510099282926143752145779952965150903266810298677033834136656602537149679044461202469259508875211179761 : Int) * 380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401 := rfl
  have hBridge19 : (q11EdgeS003G006082P04LogP5 * (q11EdgeS003G006082P04LogY ^ 2)) = q11EdgeS003G006082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04LogY ^ 2) 5 q11EdgeS003G006082P04LogP5 q11EdgeS003G006082P04LogP6 q11EdgeS003G006082P04LogP5_exact hBridge19
def q11EdgeS003G006082P04LogPositive : QI := ⟨((1097578518425 : Rat) / 1099511627776), ((1097578520573 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082P04LogPositive_exact : logPos q11EdgeS003G006082P04LogArgument q11EdgeS003G006082P04LogK = q11EdgeS003G006082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082P04LogArgument q11EdgeS003G006082P04LogK q11EdgeS003G006082P04LogDown q11EdgeS003G006082P04LogUp q11EdgeS003G006082P04LogY q11EdgeS003G006082P04LogH0 q11EdgeS003G006082P04LogP6 q11EdgeS003G006082P04LogPositive
    q11EdgeS003G006082P04LogDown_exact q11EdgeS003G006082P04LogUp_exact q11EdgeS003G006082P04LogY_exact q11EdgeS003G006082P04LogH0_exact q11EdgeS003G006082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P04LogDown = N3.frac (372941545155) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G006082P04LogUp = N3.frac (745883090311) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082P04LogY = N3.frac (-176814268733) (922697359043) := rfl
  have hBridge7 : q11EdgeS003G006082P04LogH0 = N3.frac (1569272945137225702870524857962618229304985001044313130915565272919852807149607652962496932488877060791435884172561307270732) (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785) := rfl
  have hBridge8 : q11EdgeS003G006082P04LogP6 = N3.frac (933700756351551468481071454887417510099282926143752145779952965150903266810298677033834136656602537149679044461202469259508875211179761) (380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (372941545155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372941545154 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (922697359043 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 922697359042 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-176814268733 : Int) * 1 < (0 : Int) * 922697359043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176814268732 rfl
  have hBridge16 : q11EdgeS003G006082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G006082P04LogY) = N3.frac (176814268733) (922697359043) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-176814268733) (922697359043))
  have hInt18 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-176814268733 : Int) * (1569272945137225702870524857962618229304985001044313130915565272919852807149607652962496932488877060791435884172561307270732 : Int) * (1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755 : Int) = (-277469848236919790989423791740559034464616233791183467571105368498653341814155151286424336191776467160176122089026716328684994633622556 : Int) * 922697359043 * 1549872650471763100514692962418313598014215836452984723468560035876592079399476017227083146503185872751385679450718576972785 := rfl
  have hBridge22 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogH0) = N3.frac (-277469848236919790989423791740559034464616233791183467571105368498653341814155151286424336191776467160176122089026716328684994633622556) (1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-277469848236919790989423791740559034464616233791183467571105368498653341814155151286424336191776467160176122089026716328684994633622556 : Int) * (1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755 : Int) = (-554939696473839581978847583481118068929232467582366935142210736997306683628310302572848672383552934320352244178053432657369989267245112 : Int) * 1 * 1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogH0)) = N3.frac (-554939696473839581978847583481118068929232467582366935142210736997306683628310302572848672383552934320352244178053432657369989267245112) (1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351374797559481085604788555151104395532568499981993205111530013862931178333990568474944932292021289347492713980067568076699391336480438919161201371441252243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176814268733 : Int) * (933700756351551468481071454887417510099282926143752145779952965150903266810298677033834136656602537149679044461202469259508875211179761 : Int) * (351374797559481085604788555151104395532568499981993205111530013862931178333990568474944932292021289347492713980067568076699391336480438919161201371441252243 : Int) = (165091616449748577969492947548239125891064352813779983292881995464291994115483750013054724372149567142352966412061708591973973777188100387424712813 : Int) * 922697359043 * 380812618694301630705039858069852437537501226518499932512795364752833304305164632415321406699899819328947512191722687105312626987753192386332401 := rfl
  have hBridge32 : ((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) = N3.frac (165091616449748577969492947548239125891064352813779983292881995464291994115483750013054724372149567142352966412061708591973973777188100387424712813) (351374797559481085604788555151104395532568499981993205111530013862931178333990568474944932292021289347492713980067568076699391336480438919161201371441252243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (922697359043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-176814268733 : Int) * (-176814268733 : Int) * (851370416384926853875849 : Int) = (31263285627585541425289 : Int) * 922697359043 * 922697359043 := rfl
  have hBridge37 : (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) = N3.frac (31263285627585541425289) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G006082P04LogY ^ 2) = (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogY) := pow_two q11EdgeS003G006082P04LogY
  have hBridge39 : (q11EdgeS003G006082P04LogY ^ 2) = N3.frac (31263285627585541425289) (851370416384926853875849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 851370416384926853875849 - (31263285627585541425289 : Int) * 1) * (851370416384926853875849 : Int) = (820107130757341312450560 : Int) * 1 * 851370416384926853875849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2)) = N3.frac (820107130757341312450560) (851370416384926853875849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (351374797559481085604788555151104395532568499981993205111530013862931178333990568474944932292021289347492713980067568076699391336480438919161201371441252243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (851370416384926853875849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (338471917159805042547689306985999832828572121861833802721689512421205336353854017422438172172339544484169269387959042758471311413689730048035746125625425920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (820107130757341312450560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (165091616449748577969492947548239125891064352813779983292881995464291994115483750013054724372149567142352966412061708591973973777188100387424712813 : Int) * 851370416384926853875849 * (338471917159805042547689306985999832828572121861833802721689512421205336353854017422438172172339544484169269387959042758471311413689730048035746125625425920 : Int) = (165091616449748577969492947548239125891064352813779983292881995464291994115483750013054724372149567142352966412061708591973973777188100387424712813 : Int) * 351374797559481085604788555151104395532568499981993205111530013862931178333990568474944932292021289347492713980067568076699391336480438919161201371441252243 * (820107130757341312450560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) / ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2))) = N3.frac (165091616449748577969492947548239125891064352813779983292881995464291994115483750013054724372149567142352966412061708591973973777188100387424712813) (338471917159805042547689306985999832828572121861833802721689512421205336353854017422438172172339544484169269387959042758471311413689730048035746125625425920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (338471917159805042547689306985999832828572121861833802721689512421205336353854017422438172172339544484169269387959042758471311413689730048035746125625425920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (169235958579902521273844653492999916414286060930916901360844756210602668176927008711219086086169772242084634693979521379235655706844865024017873062812712960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (165091616449748577969492947548239125891064352813779983292881995464291994115483750013054724372149567142352966412061708591973973777188100387424712813 : Int) * (169235958579902521273844653492999916414286060930916901360844756210602668176927008711219086086169772242084634693979521379235655706844865024017873062812712960 : Int) = (165091616449748577969492947548239125891064352813779983292881995464291994115483750013054724372149567142352966412061708591973973777188100387424712813 : Int) * 1 * 338471917159805042547689306985999832828572121861833802721689512421205336353854017422438172172339544484169269387959042758471311413689730048035746125625425920 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) / ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2)))) = N3.frac (165091616449748577969492947548239125891064352813779983292881995464291994115483750013054724372149567142352966412061708591973973777188100387424712813) (169235958579902521273844653492999916414286060930916901360844756210602668176927008711219086086169772242084634693979521379235655706844865024017873062812712960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G006082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G006082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G006082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G006082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((745883090311 : Int) * 549755813888 - (372941545155 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G006082P04LogUp - q11EdgeS003G006082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (745883090310 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (372941545155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (745883090310 : Int) = (1 : Int) * 1099511627776 * (372941545155 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G006082P04LogUp - q11EdgeS003G006082P04LogDown) / q11EdgeS003G006082P04LogDown) = N3.frac (1) (745883090310) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (169235958579902521273844653492999916414286060930916901360844756210602668176927008711219086086169772242084634693979521379235655706844865024017873062812712960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-554939696473839581978847583481118068929232467582366935142210736997306683628310302572848672383552934320352244178053432657369989267245112 : Int) * 169235958579902521273844653492999916414286060930916901360844756210602668176927008711219086086169772242084634693979521379235655706844865024017873062812712960 - (165091616449748577969492947548239125891064352813779983292881995464291994115483750013054724372149567142352966412061708591973973777188100387424712813 : Int) * 1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755) * (39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760 : Int) = (-15170333445419845323741437668712214079600040242663095335815069897121675434782557403989762416415492503839330806239589129140029040672360628131601659892338715227 : Int) * 1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755 * 169235958579902521273844653492999916414286060930916901360844756210602668176927008711219086086169772242084634693979521379235655706844865024017873062812712960 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) / ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2))))) = N3.frac (-15170333445419845323741437668712214079600040242663095335815069897121675434782557403989762416415492503839330806239589129140029040672360628131601659892338715227) (39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G006082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15170333445419845323741437668712214079600040242663095335815069897121675434782557403989762416415492503839330806239589129140029040672360628131601659892338715227 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760) * (3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000 : Int) = (3721692474137018911115607736122751039253489689966794076303063314290942880237160907203235213529553343135083592763962625867838079355638685771247596511177411857087730182197909 : Int) * 39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) / ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2))))) + ((q11EdgeS003G006082P04LogK : Rat) * L2.lo)) = N3.frac (3721692474137018911115607736122751039253489689966794076303063314290942880237160907203235213529553343135083592763962625867838079355638685771247596511177411857087730182197909) (3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (169235958579902521273844653492999916414286060930916901360844756210602668176927008711219086086169772242084634693979521379235655706844865024017873062812712960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-554939696473839581978847583481118068929232467582366935142210736997306683628310302572848672383552934320352244178053432657369989267245112 : Int) * 169235958579902521273844653492999916414286060930916901360844756210602668176927008711219086086169772242084634693979521379235655706844865024017873062812712960 + (165091616449748577969492947548239125891064352813779983292881995464291994115483750013054724372149567142352966412061708591973973777188100387424712813 : Int) * 1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755) * (39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760 : Int) = (-15170333369147518523957594646806472312313564080991364335848717615810193530279656122636269910384209843906230786472518646767519671180384743070699280902121395621 : Int) * 1430063401443270440888844550441396007505492081465756212979264007745424843124908286493445591292664265173450622547908185841407833184644755 * 169235958579902521273844653492999916414286060930916901360844756210602668176927008711219086086169772242084634693979521379235655706844865024017873062812712960 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) / ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2))))) = N3.frac (-15170333369147518523957594646806472312313564080991364335848717615810193530279656122636269910384209843906230786472518646767519671180384743070699280902121395621) (39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (745883090310 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7818701286391496482851622991376596138340016015008360842871027736929843269774027802458321777181043477584310122861853887720687293656232764109625735501947338752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15170333369147518523957594646806472312313564080991364335848717615810193530279656122636269910384209843906230786472518646767519671180384743070699280902121395621 : Int) * 745883090310 + (1 : Int) * 39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760) * (7818701286391496482851622991376596138340016015008360842871027736929843269774027802458321777181043477584310122861853887720687293656232764109625735501947338752 : Int) = (-3034066673819021229202560438493409938063141841108231593091394909737134600004660414253381066393021173332998903306445545346994526916355072328484350683501941025 : Int) * 39093506431957482414258114956882980691700080075041804214355138684649216348870139012291608885905217387921550614309269438603436468281163820548128677509736693760 * 745883090310 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) / ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2))))) + ((q11EdgeS003G006082P04LogUp - q11EdgeS003G006082P04LogDown) / q11EdgeS003G006082P04LogDown)) = N3.frac (-3034066673819021229202560438493409938063141841108231593091394909737134600004660414253381066393021173332998903306445545346994526916355072328484350683501941025) (7818701286391496482851622991376596138340016015008360842871027736929843269774027802458321777181043477584310122861853887720687293656232764109625735501947338752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G006082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7818701286391496482851622991376596138340016015008360842871027736929843269774027802458321777181043477584310122861853887720687293656232764109625735501947338752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3034066673819021229202560438493409938063141841108231593091394909737134600004660414253381066393021173332998903306445545346994526916355072328484350683501941025 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7818701286391496482851622991376596138340016015008360842871027736929843269774027802458321777181043477584310122861853887720687293656232764109625735501947338752) * (3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000 : Int) = (3721692481415913257143632646964605073115875179147902868774137943939731908708913608971362227417733781672578205217344339466175205831850596530828855228847026433722733973532011 : Int) * 7818701286391496482851622991376596138340016015008360842871027736929843269774027802458321777181043477584310122861853887720687293656232764109625735501947338752 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) / ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2))))) + ((q11EdgeS003G006082P04LogUp - q11EdgeS003G006082P04LogDown) / q11EdgeS003G006082P04LogDown)) + ((q11EdgeS003G006082P04LogK : Rat) * L2.hi)) = N3.frac (3721692481415913257143632646964605073115875179147902868774137943939731908708913608971362227417733781672578205217344339466175205831850596530828855228847026433722733973532011) (3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1097578518425 : Int) * 3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000 ≤ (3721692474137018911115607736122751039253489689966794076303063314290942880237160907203235213529553343135083592763962625867838079355638685771247596511177411857087730182197909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3262144592681440238095405094707722907088111267148607550141118785951796436241093544781073571590406903405656695093398062825955720324305923660759252816493295465507981973520384 rfl
  have hInt115 : (3721692474137018911115607736122751039253489689966794076303063314290942880237160907203235213529553343135083592763962625867838079355638685771247596511177411857087730182197909 : Int) * 1099511627776 < ((1097578518425 : Int)+1) * 3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 466102709560598718952831271266987623355087897722780333460559936873179182967255588928987395464457730909981905666992165312341977532708143087681363553682704534492018026479615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) / ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2))))) + ((q11EdgeS003G006082P04LogK : Rat) * L2.lo))) = N3.frac (1097578518425) 1099511627776 := root129_rdn_cert (1097578518425 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1097578520573 : Int)-1) * 3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000 < (3721692481415913257143632646964605073115875179147902868774137943939731908708913608971362227417733781672578205217344339466175205831850596530828855228847026433722733973532011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1944157489820469289536126628827507633462469966695860898453276762915564752714709824191610127958259175177589696915466428574943362901542975566664242579111410695197914652737535 rfl
  have hInt119 : (3721692481415913257143632646964605073115875179147902868774137943939731908708913608971362227417733781672578205217344339466175205831850596530828855228847026433722733973532011 : Int) * 1099511627776 ≤ (1097578520573 : Int) * 3728247302242038957048236365974710530443199164871387883601678722824975619208349133710060967054864634315638600760390228138297697857014066748440616370176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1784089812421569667512109737147202896980729198175526985148401959909410866493639309518450839096605459138048903844923799563354334955471091181776373791064589304802085347262464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) / ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2))))) + ((q11EdgeS003G006082P04LogUp - q11EdgeS003G006082P04LogDown) / q11EdgeS003G006082P04LogDown)) + ((q11EdgeS003G006082P04LogK : Rat) * L2.hi))) = N3.frac (1097578520573) 1099511627776 := root129_rup_cert (1097578520573 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G006082P04LogPositive.lo = N3.frac (1097578518425) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G006082P04LogPositive.hi = N3.frac (1097578520573) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1097578518425 : Int) * 1099511627776 = (1097578518425 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) / ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2))))) + ((q11EdgeS003G006082P04LogK : Rat) * L2.lo))) = q11EdgeS003G006082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1097578520573 : Int) * 1099511627776 = (1097578520573 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G006082P04LogY * q11EdgeS003G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P04LogY) * q11EdgeS003G006082P04LogP6) / ((1 : Rat) - (q11EdgeS003G006082P04LogY ^ 2))))) + ((q11EdgeS003G006082P04LogUp - q11EdgeS003G006082P04LogDown) / q11EdgeS003G006082P04LogDown)) + ((q11EdgeS003G006082P04LogK : Rat) * L2.hi))) = q11EdgeS003G006082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G006082P04LogValue : QI := ⟨((1097578518425 : Rat) / 1099511627776), ((1097578520573 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082P04LogValue_exact : logI q11EdgeS003G006082P04LogArgument = q11EdgeS003G006082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082P04LogArgument q11EdgeS003G006082P04LogK q11EdgeS003G006082P04LogPositive q11EdgeS003G006082P04LogValue q11EdgeS003G006082P04LogK_exact q11EdgeS003G006082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P04LogArgument = N3.frac (69129026702835332236983752470786136014506041) (25475898858682115980209165386272176025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt7 : (0 : Int) * 25475898858682115980209165386272176025000000 < (69129026702835332236983752470786136014506041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69129026702835332236983752470786136014506040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P04LogPositive.lo = N3.frac (1097578518425) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G006082P04LogPositive.hi = N3.frac (1097578520573) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G006082P04LogValue.lo = N3.frac (1097578518425) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G006082P04LogValue.hi = N3.frac (1097578520573) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1097578518425 : Int) * 1099511627776 = (1097578518425 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G006082P04LogPositive.lo = q11EdgeS003G006082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1097578520573 : Int) * 1099511627776 = (1097578520573 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G006082P04LogPositive.hi = q11EdgeS003G006082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082P04AtanMagnitude : Rat := ((8239361544075321803179 : Rat) / 1114427229050000000000)
def q11EdgeS003G006082P04AtanReduced : Rat := ((1114427229050000000000 : Rat) / 8239361544075321803179)
def q11EdgeS003G006082P04AtanRatio : Rat := ((-3781652627875321803179 : Rat) / 34071873405351287212716)
def q11EdgeS003G006082P04AtanDown : Rat := ((-61017646243 : Rat) / 549755813888)
def q11EdgeS003G006082P04AtanUp : Rat := ((-122035292485 : Rat) / 1099511627776)
def q11EdgeS003G006082P04AtanIndex : Nat := 1
theorem q11EdgeS003G006082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082P04AtanArgument = q11EdgeS003G006082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082P04AtanArgument = N3.frac (8239361544075321803179) (1114427229050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (0 : Int) * 1114427229050000000000 ≤ (8239361544075321803179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8239361544075321803179 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082P04AtanMagnitude = N3.frac (8239361544075321803179) (1114427229050000000000) := rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8239361544075321803179 : Int) * 1114427229050000000000 = (8239361544075321803179 : Int) * 1114427229050000000000 := rfl
  have hBridge11 : q11EdgeS003G006082P04AtanArgument = q11EdgeS003G006082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082P04AtanMagnitude = q11EdgeS003G006082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G006082P04AtanMagnitude = N3.frac (8239361544075321803179) (1114427229050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (1 : Int) * 1114427229050000000000 < (8239361544075321803179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7124934315025321803178 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8239361544075321803179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8239361544075321803179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1114427229050000000000 * (8239361544075321803179 : Int) = (1114427229050000000000 : Int) * 1 * (8239361544075321803179 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082P04AtanMagnitude) = N3.frac (1114427229050000000000) (8239361544075321803179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082P04AtanReduced = N3.frac (1114427229050000000000) (8239361544075321803179) := rfl
  have hInt14 : (8239361544075321803179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8239361544075321803179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114427229050000000000 : Int) * 8239361544075321803179 = (1114427229050000000000 : Int) * 8239361544075321803179 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082P04AtanMagnitude) = q11EdgeS003G006082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082P04AtanIndex_exact : atIdx q11EdgeS003G006082P04AtanReduced = q11EdgeS003G006082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G006082P04AtanReduced = N3.frac (1114427229050000000000) (8239361544075321803179) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8239361544075321803179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8239361544075321803178 rfl
  have hInt12 : (1 : Int) * 8239361544075321803179 ≤ (1114427229050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 676056288324678196821 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G006082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8239361544075321803179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8239361544075321803178 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1114427229050000000000 : Int) * 8 < (3 : Int) * 8239361544075321803179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15802666799825965409536 rfl
  have hBridge25 : q11EdgeS003G006082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G006082P04AtanIndex]
theorem q11EdgeS003G006082P04AtanRatio_exact : (q11EdgeS003G006082P04AtanReduced - (q11EdgeS003G006082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082P04AtanReduced * ((q11EdgeS003G006082P04AtanIndex : Rat) / 4)) = q11EdgeS003G006082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G006082P04AtanReduced = N3.frac (1114427229050000000000) (8239361544075321803179) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G006082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G006082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G006082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8239361544075321803179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32957446176301287212716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1114427229050000000000 : Int) * 4 - (1 : Int) * 8239361544075321803179) * (32957446176301287212716 : Int) = (-3781652627875321803179 : Int) * 8239361544075321803179 * 4 := rfl
  have hBridge16 : (q11EdgeS003G006082P04AtanReduced - ((q11EdgeS003G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3781652627875321803179) (32957446176301287212716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8239361544075321803179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8239361544075321803179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114427229050000000000 : Int) * (1 : Int) * (8239361544075321803179 : Int) = (278606807262500000000 : Int) * 8239361544075321803179 * 4 := rfl
  have hBridge22 : (q11EdgeS003G006082P04AtanReduced * ((q11EdgeS003G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (278606807262500000000) (8239361544075321803179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8239361544075321803179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8239361544075321803179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8239361544075321803179 + (278606807262500000000 : Int) * 1) * (8239361544075321803179 : Int) = (8517968351337821803179 : Int) * 1 * 8239361544075321803179 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082P04AtanReduced * ((q11EdgeS003G006082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8517968351337821803179) (8239361544075321803179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32957446176301287212716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8239361544075321803179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34071873405351287212716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8517968351337821803179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3781652627875321803179 : Int) * 8239361544075321803179 * (34071873405351287212716 : Int) = (-3781652627875321803179 : Int) * 32957446176301287212716 * (8517968351337821803179 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082P04AtanReduced - ((q11EdgeS003G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P04AtanReduced * ((q11EdgeS003G006082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3781652627875321803179) (34071873405351287212716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082P04AtanRatio = N3.frac (-3781652627875321803179) (34071873405351287212716) := rfl
  have hInt35 : (34071873405351287212716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34071873405351287212716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3781652627875321803179 : Int) * 34071873405351287212716 = (-3781652627875321803179 : Int) * 34071873405351287212716 := rfl
  have hBridge38 : ((q11EdgeS003G006082P04AtanReduced - ((q11EdgeS003G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P04AtanReduced * ((q11EdgeS003G006082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082P04AtanDown_exact : rdn q11EdgeS003G006082P04AtanRatio = q11EdgeS003G006082P04AtanDown := by
  have hBridge1 : q11EdgeS003G006082P04AtanRatio = N3.frac (-3781652627875321803179) (34071873405351287212716) := rfl
  have hInt2 : 0 < (34071873405351287212716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-122035292486 : Int) * 34071873405351287212716 ≤ (-3781652627875321803179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9426104387222976952072 rfl
  have hInt4 : (-3781652627875321803179 : Int) * 1099511627776 < ((-122035292486 : Int)+1) * 34071873405351287212716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24645769018128310260643 rfl
  have hBridge5 : (rdn q11EdgeS003G006082P04AtanRatio) = N3.frac (-122035292486) 1099511627776 := root129_rdn_cert (-122035292486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-122035292486 : Int) * 549755813888 = (-61017646243 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082P04AtanRatio) = q11EdgeS003G006082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082P04AtanUp_exact : rup q11EdgeS003G006082P04AtanRatio = q11EdgeS003G006082P04AtanUp := by
  have hBridge1 : q11EdgeS003G006082P04AtanRatio = N3.frac (-3781652627875321803179) (34071873405351287212716) := rfl
  have hInt2 : 0 < (34071873405351287212716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-122035292485 : Int)-1) * 34071873405351287212716 < (-3781652627875321803179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9426104387222976952071 rfl
  have hInt4 : (-3781652627875321803179 : Int) * 1099511627776 ≤ (-122035292485 : Int) * 34071873405351287212716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24645769018128310260644 rfl
  have hBridge5 : (rup q11EdgeS003G006082P04AtanRatio) = N3.frac (-122035292485) 1099511627776 := root129_rup_cert (-122035292485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P04AtanUp = N3.frac (-122035292485) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-122035292485 : Int) * 1099511627776 = (-122035292485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082P04AtanRatio) = q11EdgeS003G006082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082P04AtanH0 : Rat := ((8702171857486165578939636968024582370267886759093043713504603762087802856560015607936841826050428743437246775261155913677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G006082P04AtanH1 : Rat := ((9566363553224149388287717935021723837781258903062420596666467995141988471052967221649783428195867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G006082P04AtanH2 : Rat := ((18964894430831773855216504182210932878766484877638574320354073080640171837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G006082P04AtanH3 : Rat := ((8957270121198341753130617097684330992619012450415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G006082P04AtanH4 : Rat := ((3291037625562907202306543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G006082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P04AtanP1 : Rat := ((3723153153035892015049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G006082P04AtanP2 : Rat := ((13861869400961104346995703835738277642472401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G006082P04AtanP3 : Rat := ((51609862767160087305025629385769191607371191783799312658259162649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G006082P04AtanP4 : Rat := ((192151423289301765876577179429980152806489915182832436557663602992090276356940046704801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G006082P04AtanP5 : Rat := ((715409177479898202568232522504121731449615547461967013260946665192714146273854353947916964439472480352550249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G006082P04AtanP6 : Rat := ((2663577934845097063975248831979931332089504554520561170819255682072192506598287299987181411682143651131191955269720187362636697201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G006082P04AtanH6_exact : hsum (-q11EdgeS003G006082P04AtanDown ^ 2) 6 0 = q11EdgeS003G006082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge8 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (-3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082P04AtanH5_exact : hsum (-q11EdgeS003G006082P04AtanDown ^ 2) 5 1 = q11EdgeS003G006082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge8 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (-3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3723153153035892015049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH6)) = q11EdgeS003G006082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P04AtanDown ^ 2) 5 0 q11EdgeS003G006082P04AtanH6 q11EdgeS003G006082P04AtanH5 q11EdgeS003G006082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_246e81760172dd6a : q11EdgeS003G006082P04AtanH4 = N3.frac (3291037625562907202306543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanH4_exact : hsum (-q11EdgeS003G006082P04AtanDown ^ 2) 4 2 = q11EdgeS003G006082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge8 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (-3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P04AtanH4 = N3.frac (3291037625562907202306543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_246e81760172dd6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3723153153035892015049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3723153153035892015049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH5) = N3.frac (-3723153153035892015049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3723153153035892015049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3291037625562907202306543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH5)) = N3.frac (3291037625562907202306543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3291037625562907202306543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3291037625562907202306543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH5)) = q11EdgeS003G006082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P04AtanDown ^ 2) 4 1 q11EdgeS003G006082P04AtanH5 q11EdgeS003G006082P04AtanH4 q11EdgeS003G006082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d04595863cd504b9 : q11EdgeS003G006082P04AtanH3 = N3.frac (8957270121198341753130617097684330992619012450415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanH3_exact : hsum (-q11EdgeS003G006082P04AtanDown ^ 2) 3 3 = q11EdgeS003G006082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge8 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (-3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P04AtanH3 = N3.frac (8957270121198341753130617097684330992619012450415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d04595863cd504b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P04AtanH4 = N3.frac (3291037625562907202306543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_246e81760172dd6a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3723153153035892015049 : Int) * (3291037625562907202306543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-12253037112374293322097543535381455928867165607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH4) = N3.frac (-12253037112374293322097543535381455928867165607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-12253037112374293322097543535381455928867165607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8957270121198341753130617097684330992619012450415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH4)) = N3.frac (8957270121198341753130617097684330992619012450415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8957270121198341753130617097684330992619012450415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8957270121198341753130617097684330992619012450415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH4)) = q11EdgeS003G006082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P04AtanDown ^ 2) 3 2 q11EdgeS003G006082P04AtanH4 q11EdgeS003G006082P04AtanH3 q11EdgeS003G006082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ef4aa7ee88bc8e48 : q11EdgeS003G006082P04AtanH2 = N3.frac (18964894430831773855216504182210932878766484877638574320354073080640171837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanH2_exact : hsum (-q11EdgeS003G006082P04AtanDown ^ 2) 2 4 = q11EdgeS003G006082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge8 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (-3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P04AtanH2 = N3.frac (18964894430831773855216504182210932878766484877638574320354073080640171837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef4aa7ee88bc8e48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P04AtanH3 = N3.frac (8957270121198341753130617097684330992619012450415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d04595863cd504b9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3723153153035892015049 : Int) * (8957270121198341753130617097684330992619012450415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-33349288494333792710527813604196335085597838643547442111288813546295335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH3) = N3.frac (-33349288494333792710527813604196335085597838643547442111288813546295335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-33349288494333792710527813604196335085597838643547442111288813546295335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18964894430831773855216504182210932878766484877638574320354073080640171837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH3)) = N3.frac (18964894430831773855216504182210932878766484877638574320354073080640171837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18964894430831773855216504182210932878766484877638574320354073080640171837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18964894430831773855216504182210932878766484877638574320354073080640171837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH3)) = q11EdgeS003G006082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P04AtanDown ^ 2) 2 3 q11EdgeS003G006082P04AtanH3 q11EdgeS003G006082P04AtanH2 q11EdgeS003G006082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dd1822c556aced11 : q11EdgeS003G006082P04AtanH1 = N3.frac (9566363553224149388287717935021723837781258903062420596666467995141988471052967221649783428195867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanH1_exact : hsum (-q11EdgeS003G006082P04AtanDown ^ 2) 1 5 = q11EdgeS003G006082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge8 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (-3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P04AtanH1 = N3.frac (9566363553224149388287717935021723837781258903062420596666467995141988471052967221649783428195867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd1822c556aced11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P04AtanH2 = N3.frac (18964894430831773855216504182210932878766484877638574320354073080640171837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef4aa7ee88bc8e48
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3723153153035892015049 : Int) * (18964894430831773855216504182210932878766484877638574320354073080640171837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-70609206497144147517946403360435116773911891163883892743036133899666932371407134899127549975013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH2) = N3.frac (-70609206497144147517946403360435116773911891163883892743036133899666932371407134899127549975013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-70609206497144147517946403360435116773911891163883892743036133899666932371407134899127549975013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9566363553224149388287717935021723837781258903062420596666467995141988471052967221649783428195867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH2)) = N3.frac (9566363553224149388287717935021723837781258903062420596666467995141988471052967221649783428195867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9566363553224149388287717935021723837781258903062420596666467995141988471052967221649783428195867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9566363553224149388287717935021723837781258903062420596666467995141988471052967221649783428195867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH2)) = q11EdgeS003G006082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P04AtanDown ^ 2) 1 4 q11EdgeS003G006082P04AtanH2 q11EdgeS003G006082P04AtanH1 q11EdgeS003G006082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_59ef947660a96b6e : q11EdgeS003G006082P04AtanH0 = N3.frac (8702171857486165578939636968024582370267886759093043713504603762087802856560015607936841826050428743437246775261155913677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanH0_exact : hsum (-q11EdgeS003G006082P04AtanDown ^ 2) 0 6 = q11EdgeS003G006082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge8 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (-3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P04AtanH0 = N3.frac (8702171857486165578939636968024582370267886759093043713504603762087802856560015607936841826050428743437246775261155913677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_59ef947660a96b6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P04AtanH1 = N3.frac (9566363553224149388287717935021723837781258903062420596666467995141988471052967221649783428195867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd1822c556aced11
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3723153153035892015049 : Int) * (9566363553224149388287717935021723837781258903062420596666467995141988471052967221649783428195867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-35617036626274131175362964583265427146596221525373739579609783237728403487205817250385858632850149068031047869283602483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH1) = N3.frac (-35617036626274131175362964583265427146596221525373739579609783237728403487205817250385858632850149068031047869283602483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-35617036626274131175362964583265427146596221525373739579609783237728403487205817250385858632850149068031047869283602483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8702171857486165578939636968024582370267886759093043713504603762087802856560015607936841826050428743437246775261155913677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH1)) = N3.frac (8702171857486165578939636968024582370267886759093043713504603762087802856560015607936841826050428743437246775261155913677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8702171857486165578939636968024582370267886759093043713504603762087802856560015607936841826050428743437246775261155913677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8702171857486165578939636968024582370267886759093043713504603762087802856560015607936841826050428743437246775261155913677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P04AtanDown ^ 2)) * q11EdgeS003G006082P04AtanH1)) = q11EdgeS003G006082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P04AtanDown ^ 2) 0 5 q11EdgeS003G006082P04AtanH1 q11EdgeS003G006082P04AtanH0 q11EdgeS003G006082P04AtanH1_exact hBridge33
theorem q11EdgeS003G006082P04AtanP0_exact : (q11EdgeS003G006082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G006082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e82490436025f278 : q11EdgeS003G006082P04AtanP1 = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanP1_exact : (q11EdgeS003G006082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G006082P04AtanP1 = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e82490436025f278
  have hBridge2 : q11EdgeS003G006082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge10 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3723153153035892015049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P04AtanP0 * (q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3723153153035892015049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3723153153035892015049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P04AtanP0 * (q11EdgeS003G006082P04AtanDown ^ 2)) = q11EdgeS003G006082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04AtanDown ^ 2) 0 q11EdgeS003G006082P04AtanP0 q11EdgeS003G006082P04AtanP1 q11EdgeS003G006082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_47cda8cd5640b1e4 : q11EdgeS003G006082P04AtanP2 = N3.frac (13861869400961104346995703835738277642472401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanP2_exact : (q11EdgeS003G006082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G006082P04AtanP2 = N3.frac (13861869400961104346995703835738277642472401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_47cda8cd5640b1e4
  have hBridge2 : q11EdgeS003G006082P04AtanP1 = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e82490436025f278
  have hBridge3 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge10 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3723153153035892015049 : Int) * (3723153153035892015049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13861869400961104346995703835738277642472401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P04AtanP1 * (q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (13861869400961104346995703835738277642472401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13861869400961104346995703835738277642472401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13861869400961104346995703835738277642472401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P04AtanP1 * (q11EdgeS003G006082P04AtanDown ^ 2)) = q11EdgeS003G006082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04AtanDown ^ 2) 1 q11EdgeS003G006082P04AtanP1 q11EdgeS003G006082P04AtanP2 q11EdgeS003G006082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7bca583794bfab3c : q11EdgeS003G006082P04AtanP3 = N3.frac (51609862767160087305025629385769191607371191783799312658259162649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanP3_exact : (q11EdgeS003G006082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G006082P04AtanP3 = N3.frac (51609862767160087305025629385769191607371191783799312658259162649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7bca583794bfab3c
  have hBridge2 : q11EdgeS003G006082P04AtanP2 = N3.frac (13861869400961104346995703835738277642472401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_47cda8cd5640b1e4
  have hBridge3 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge10 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13861869400961104346995703835738277642472401 : Int) * (3723153153035892015049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (51609862767160087305025629385769191607371191783799312658259162649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P04AtanP2 * (q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (51609862767160087305025629385769191607371191783799312658259162649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51609862767160087305025629385769191607371191783799312658259162649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (51609862767160087305025629385769191607371191783799312658259162649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P04AtanP2 * (q11EdgeS003G006082P04AtanDown ^ 2)) = q11EdgeS003G006082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04AtanDown ^ 2) 2 q11EdgeS003G006082P04AtanP2 q11EdgeS003G006082P04AtanP3 q11EdgeS003G006082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_52f5e279e0c2c037 : q11EdgeS003G006082P04AtanP4 = N3.frac (192151423289301765876577179429980152806489915182832436557663602992090276356940046704801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanP4_exact : (q11EdgeS003G006082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G006082P04AtanP4 = N3.frac (192151423289301765876577179429980152806489915182832436557663602992090276356940046704801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_52f5e279e0c2c037
  have hBridge2 : q11EdgeS003G006082P04AtanP3 = N3.frac (51609862767160087305025629385769191607371191783799312658259162649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7bca583794bfab3c
  have hBridge3 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge10 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51609862767160087305025629385769191607371191783799312658259162649 : Int) * (3723153153035892015049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (192151423289301765876577179429980152806489915182832436557663602992090276356940046704801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P04AtanP3 * (q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (192151423289301765876577179429980152806489915182832436557663602992090276356940046704801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192151423289301765876577179429980152806489915182832436557663602992090276356940046704801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (192151423289301765876577179429980152806489915182832436557663602992090276356940046704801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P04AtanP3 * (q11EdgeS003G006082P04AtanDown ^ 2)) = q11EdgeS003G006082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04AtanDown ^ 2) 3 q11EdgeS003G006082P04AtanP3 q11EdgeS003G006082P04AtanP4 q11EdgeS003G006082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0ef4dcc9d980e188 : q11EdgeS003G006082P04AtanP5 = N3.frac (715409177479898202568232522504121731449615547461967013260946665192714146273854353947916964439472480352550249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanP5_exact : (q11EdgeS003G006082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G006082P04AtanP5 = N3.frac (715409177479898202568232522504121731449615547461967013260946665192714146273854353947916964439472480352550249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ef4dcc9d980e188
  have hBridge2 : q11EdgeS003G006082P04AtanP4 = N3.frac (192151423289301765876577179429980152806489915182832436557663602992090276356940046704801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_52f5e279e0c2c037
  have hBridge3 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge10 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192151423289301765876577179429980152806489915182832436557663602992090276356940046704801 : Int) * (3723153153035892015049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (715409177479898202568232522504121731449615547461967013260946665192714146273854353947916964439472480352550249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P04AtanP4 * (q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (715409177479898202568232522504121731449615547461967013260946665192714146273854353947916964439472480352550249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (715409177479898202568232522504121731449615547461967013260946665192714146273854353947916964439472480352550249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (715409177479898202568232522504121731449615547461967013260946665192714146273854353947916964439472480352550249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P04AtanP4 * (q11EdgeS003G006082P04AtanDown ^ 2)) = q11EdgeS003G006082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04AtanDown ^ 2) 4 q11EdgeS003G006082P04AtanP4 q11EdgeS003G006082P04AtanP5 q11EdgeS003G006082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b6ed8edb57263dc6 : q11EdgeS003G006082P04AtanP6 = N3.frac (2663577934845097063975248831979931332089504554520561170819255682072192506598287299987181411682143651131191955269720187362636697201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanP6_exact : (q11EdgeS003G006082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G006082P04AtanP6 = N3.frac (2663577934845097063975248831979931332089504554520561170819255682072192506598287299987181411682143651131191955269720187362636697201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b6ed8edb57263dc6
  have hBridge2 : q11EdgeS003G006082P04AtanP5 = N3.frac (715409177479898202568232522504121731449615547461967013260946665192714146273854353947916964439472480352550249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ef4dcc9d980e188
  have hBridge3 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61017646243 : Int) * (-61017646243 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3723153153035892015049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P04AtanDown ^ 2) = (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanDown) := pow_two q11EdgeS003G006082P04AtanDown
  have hBridge10 : (q11EdgeS003G006082P04AtanDown ^ 2) = N3.frac (3723153153035892015049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (715409177479898202568232522504121731449615547461967013260946665192714146273854353947916964439472480352550249 : Int) * (3723153153035892015049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2663577934845097063975248831979931332089504554520561170819255682072192506598287299987181411682143651131191955269720187362636697201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P04AtanP5 * (q11EdgeS003G006082P04AtanDown ^ 2)) = N3.frac (2663577934845097063975248831979931332089504554520561170819255682072192506598287299987181411682143651131191955269720187362636697201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2663577934845097063975248831979931332089504554520561170819255682072192506598287299987181411682143651131191955269720187362636697201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2663577934845097063975248831979931332089504554520561170819255682072192506598287299987181411682143651131191955269720187362636697201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P04AtanP5 * (q11EdgeS003G006082P04AtanDown ^ 2)) = q11EdgeS003G006082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P04AtanDown ^ 2) 5 q11EdgeS003G006082P04AtanP5 q11EdgeS003G006082P04AtanP6 q11EdgeS003G006082P04AtanP5_exact hBridge19
def q11EdgeS003G006082P04AtanSeries : QI := ⟨((-2086248899739475399930913721097191271208606210302638177616534192768631119886610618755545062563427377430094721741636587559271540223048572626720691231037707787 : Rat) / (45045 * 2 ^ 507)), ((-2086248899721183674679956244526119449076744368228947963892574034545251957812670448774642084538822905770913162019820511230632654170352792264507415109159234037 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G006082P04AtanShifted : QI := ⟨((241983092467167336301476929309630301009597977127952933124134401505556428031538579609161434075333031613500698102414513608134712236646097681741642189803964985401552888845797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((241983092468911771162536561213644730104747621915402923387093825553995996031870699937867308215168475528134361895680246052412235169504223546939537726234560581495905513974299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G006082P04AtanPositive : QI := ⟨((2585332944940816857984554335742580667469646032129021705261317102994907465172316513515331660009915429682641617840385805511336448358295104505685434439123708967269343476766181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2585332944942561292854613594107330064248801055938297818803793045656873025204037480259802325828159599508207709692051217689431213154344511095896159035680611175307493924481563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G006082P04AtanValue : QI := ⟨((98705611805 : Rat) / 68719476736), ((789644894441 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_591cee6aabc28a66 : q11EdgeS003G006082P04AtanSeries.lo = N3.frac (-2086248899739475399930913721097191271208606210302638177616534192768631119886610618755545062563427377430094721741636587559271540223048572626720691231037707787) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4179954d71214e01 : q11EdgeS003G006082P04AtanSeries.hi = N3.frac (-2086248899721183674679956244526119449076744368228947963892574034545251957812670448774642084538822905770913162019820511230632654170352792264507415109159234037) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanSeries_exact : atser q11EdgeS003G006082P04AtanRatio = q11EdgeS003G006082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082P04AtanRatio q11EdgeS003G006082P04AtanDown q11EdgeS003G006082P04AtanUp q11EdgeS003G006082P04AtanH0 q11EdgeS003G006082P04AtanP6 q11EdgeS003G006082P04AtanSeries
    q11EdgeS003G006082P04AtanDown_exact q11EdgeS003G006082P04AtanUp_exact q11EdgeS003G006082P04AtanH0_exact q11EdgeS003G006082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P04AtanDown = N3.frac (-61017646243) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G006082P04AtanUp = N3.frac (-122035292485) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082P04AtanH0 = N3.frac (8702171857486165578939636968024582370267886759093043713504603762087802856560015607936841826050428743437246775261155913677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_59ef947660a96b6e
  have hBridge7 : q11EdgeS003G006082P04AtanP6 = N3.frac (2663577934845097063975248831979931332089504554520561170819255682072192506598287299987181411682143651131191955269720187362636697201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b6ed8edb57263dc6
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-61017646243 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61017646242 rfl
  have hBridge11 : q11EdgeS003G006082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-61017646243 : Int) * (8702171857486165578939636968024582370267886759093043713504603762087802856560015607936841826050428743437246775261155913677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-530986043945881062562262059565769069596820355409523104832758954106960489806703904263648797628591202945532931602777735480010631365511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanH0) = N3.frac (-530986043945881062562262059565769069596820355409523104832758954106960489806703904263648797628591202945532931602777735480010631365511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G006082P04AtanDown) = N3.frac (61017646243) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-61017646243) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (61017646243 : Int) * (2663577934845097063975248831979931332089504554520561170819255682072192506598287299987181411682143651131191955269720187362636697201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (162525256169038635652639672537650395296869142920872907990891237701248719555009737780297453812686388864631477509575266042089045145540526265843 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G006082P04AtanDown) * q11EdgeS003G006082P04AtanP6) = N3.frac (162525256169038635652639672537650395296869142920872907990891237701248719555009737780297453812686388864631477509575266042089045145540526265843) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (162525256169038635652639672537650395296869142920872907990891237701248719555009737780297453812686388864631477509575266042089045145540526265843 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (162525256169038635652639672537650395296869142920872907990891237701248719555009737780297453812686388864631477509575266042089045145540526265843 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G006082P04AtanDown) * q11EdgeS003G006082P04AtanP6) / (13 : Rat)) = N3.frac (162525256169038635652639672537650395296869142920872907990891237701248719555009737780297453812686388864631477509575266042089045145540526265843) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-530986043945881062562262059565769069596820355409523104832758954106960489806703904263648797628591202945532931602777735480010631365511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (162525256169038635652639672537650395296869142920872907990891237701248719555009737780297453812686388864631477509575266042089045145540526265843 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2086248899739475399930913721097191271208606210302638177616534192768631119886610618755545062563427377430094721741636587559271540223048572626720691231037707787 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanH0) - (((-q11EdgeS003G006082P04AtanDown) * q11EdgeS003G006082P04AtanP6) / (13 : Rat))) = N3.frac (-2086248899739475399930913721097191271208606210302638177616534192768631119886610618755545062563427377430094721741636587559271540223048572626720691231037707787) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-530986043945881062562262059565769069596820355409523104832758954106960489806703904263648797628591202945532931602777735480010631365511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (162525256169038635652639672537650395296869142920872907990891237701248719555009737780297453812686388864631477509575266042089045145540526265843 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2086248899738349099905662283352118478277920293063230874456092543516254243609340965129028845080609916075172805066804691420130183629376895543862095384015415797 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanH0) + (((-q11EdgeS003G006082P04AtanDown) * q11EdgeS003G006082P04AtanP6) / (13 : Rat))) = N3.frac (-2086248899738349099905662283352118478277920293063230874456092543516254243609340965129028845080609916075172805066804691420130183629376895543862095384015415797) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-122035292485 : Int) * 549755813888 - (-61017646243 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G006082P04AtanUp - q11EdgeS003G006082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2086248899738349099905662283352118478277920293063230874456092543516254243609340965129028845080609916075172805066804691420130183629376895543862095384015415797 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2086248899721183674679956244526119449076744368228947963892574034545251957812670448774642084538822905770913162019820511230632654170352792264507415109159234037 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanH0) + (((-q11EdgeS003G006082P04AtanDown) * q11EdgeS003G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P04AtanUp - q11EdgeS003G006082P04AtanDown)) = N3.frac (-2086248899721183674679956244526119449076744368228947963892574034545251957812670448774642084538822905770913162019820511230632654170352792264507415109159234037) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G006082P04AtanSeries.lo = N3.frac (-2086248899739475399930913721097191271208606210302638177616534192768631119886610618755545062563427377430094721741636587559271540223048572626720691231037707787) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_591cee6aabc28a66
  have hBridge53 : q11EdgeS003G006082P04AtanSeries.hi = N3.frac (-2086248899721183674679956244526119449076744368228947963892574034545251957812670448774642084538822905770913162019820511230632654170352792264507415109159234037) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4179954d71214e01
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2086248899739475399930913721097191271208606210302638177616534192768631119886610618755545062563427377430094721741636587559271540223048572626720691231037707787 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2086248899739475399930913721097191271208606210302638177616534192768631119886610618755545062563427377430094721741636587559271540223048572626720691231037707787 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanH0) - (((-q11EdgeS003G006082P04AtanDown) * q11EdgeS003G006082P04AtanP6) / (13 : Rat))) = q11EdgeS003G006082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2086248899721183674679956244526119449076744368228947963892574034545251957812670448774642084538822905770913162019820511230632654170352792264507415109159234037 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2086248899721183674679956244526119449076744368228947963892574034545251957812670448774642084538822905770913162019820511230632654170352792264507415109159234037 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G006082P04AtanDown * q11EdgeS003G006082P04AtanH0) + (((-q11EdgeS003G006082P04AtanDown) * q11EdgeS003G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P04AtanUp - q11EdgeS003G006082P04AtanDown)) = q11EdgeS003G006082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_05ea3d71e8b88426 : q11EdgeS003G006082P04AtanShifted.lo = N3.frac (241983092467167336301476929309630301009597977127952933124134401505556428031538579609161434075333031613500698102414513608134712236646097681741642189803964985401552888845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0aae1136ff2cc38e : q11EdgeS003G006082P04AtanShifted.hi = N3.frac (241983092468911771162536561213644730104747621915402923387093825553995996031870699937867308215168475528134361895680246052412235169504223546939537726234560581495905513974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanShifted_exact : atanS q11EdgeS003G006082P04AtanReduced = q11EdgeS003G006082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082P04AtanReduced q11EdgeS003G006082P04AtanRatio q11EdgeS003G006082P04AtanIndex q11EdgeS003G006082P04AtanSeries q11EdgeS003G006082P04AtanShifted
    q11EdgeS003G006082P04AtanIndex_exact q11EdgeS003G006082P04AtanRatio_exact q11EdgeS003G006082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G006082P04AtanSeries.lo = N3.frac (-2086248899739475399930913721097191271208606210302638177616534192768631119886610618755545062563427377430094721741636587559271540223048572626720691231037707787) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_591cee6aabc28a66
  have hBridge9 : q11EdgeS003G006082P04AtanSeries.hi = N3.frac (-2086248899721183674679956244526119449076744368228947963892574034545251957812670448774642084538822905770913162019820511230632654170352792264507415109159234037) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4179954d71214e01
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2086248899739475399930913721097191271208606210302638177616534192768631119886610618755545062563427377430094721741636587559271540223048572626720691231037707787 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (241983092467167336301476929309630301009597977127952933124134401505556428031538579609161434075333031613500698102414513608134712236646097681741642189803964985401552888845797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G006082P04AtanSeries.lo) = N3.frac (241983092467167336301476929309630301009597977127952933124134401505556428031538579609161434075333031613500698102414513608134712236646097681741642189803964985401552888845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2086248899721183674679956244526119449076744368228947963892574034545251957812670448774642084538822905770913162019820511230632654170352792264507415109159234037 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (241983092468911771162536561213644730104747621915402923387093825553995996031870699937867308215168475528134361895680246052412235169504223546939537726234560581495905513974299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G006082P04AtanSeries.hi) = N3.frac (241983092468911771162536561213644730104747621915402923387093825553995996031870699937867308215168475528134361895680246052412235169504223546939537726234560581495905513974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G006082P04AtanShifted.lo = N3.frac (241983092467167336301476929309630301009597977127952933124134401505556428031538579609161434075333031613500698102414513608134712236646097681741642189803964985401552888845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05ea3d71e8b88426
  have hBridge21 : q11EdgeS003G006082P04AtanShifted.hi = N3.frac (241983092468911771162536561213644730104747621915402923387093825553995996031870699937867308215168475528134361895680246052412235169504223546939537726234560581495905513974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0aae1136ff2cc38e
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (241983092467167336301476929309630301009597977127952933124134401505556428031538579609161434075333031613500698102414513608134712236646097681741642189803964985401552888845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (241983092467167336301476929309630301009597977127952933124134401505556428031538579609161434075333031613500698102414513608134712236646097681741642189803964985401552888845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G006082P04AtanSeries.lo) = q11EdgeS003G006082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (241983092468911771162536561213644730104747621915402923387093825553995996031870699937867308215168475528134361895680246052412235169504223546939537726234560581495905513974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (241983092468911771162536561213644730104747621915402923387093825553995996031870699937867308215168475528134361895680246052412235169504223546939537726234560581495905513974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G006082P04AtanSeries.hi) = q11EdgeS003G006082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G006082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6c89116d79ce228d : q11EdgeS003G006082P04AtanPositive.lo = N3.frac (2585332944940816857984554335742580667469646032129021705261317102994907465172316513515331660009915429682641617840385805511336448358295104505685434439123708967269343476766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae595da91205036d : q11EdgeS003G006082P04AtanPositive.hi = N3.frac (2585332944942561292854613594107330064248801055938297818803793045656873025204037480259802325828159599508207709692051217689431213154344511095896159035680611175307493924481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P04AtanPositive_exact : atanP q11EdgeS003G006082P04AtanMagnitude = q11EdgeS003G006082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082P04AtanMagnitude q11EdgeS003G006082P04AtanReduced q11EdgeS003G006082P04AtanShifted q11EdgeS003G006082P04AtanPositive
    q11EdgeS003G006082P04AtanReduced_exact q11EdgeS003G006082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P04AtanMagnitude = N3.frac (8239361544075321803179) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (1 : Int) * 1114427229050000000000 < (8239361544075321803179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7124934315025321803178 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082P04AtanShifted.lo = N3.frac (241983092467167336301476929309630301009597977127952933124134401505556428031538579609161434075333031613500698102414513608134712236646097681741642189803964985401552888845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05ea3d71e8b88426
  have hBridge24 : q11EdgeS003G006082P04AtanShifted.hi = N3.frac (241983092468911771162536561213644730104747621915402923387093825553995996031870699937867308215168475528134361895680246052412235169504223546939537726234560581495905513974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0aae1136ff2cc38e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (241983092468911771162536561213644730104747621915402923387093825553995996031870699937867308215168475528134361895680246052412235169504223546939537726234560581495905513974299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2585332944940816857984554335742580667469646032129021705261317102994907465172316513515331660009915429682641617840385805511336448358295104505685434439123708967269343476766181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P04AtanShifted.hi) = N3.frac (2585332944940816857984554335742580667469646032129021705261317102994907465172316513515331660009915429682641617840385805511336448358295104505685434439123708967269343476766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (241983092467167336301476929309630301009597977127952933124134401505556428031538579609161434075333031613500698102414513608134712236646097681741642189803964985401552888845797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2585332944942561292854613594107330064248801055938297818803793045656873025204037480259802325828159599508207709692051217689431213154344511095896159035680611175307493924481563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P04AtanShifted.lo) = N3.frac (2585332944942561292854613594107330064248801055938297818803793045656873025204037480259802325828159599508207709692051217689431213154344511095896159035680611175307493924481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082P04AtanPositive.lo = N3.frac (2585332944940816857984554335742580667469646032129021705261317102994907465172316513515331660009915429682641617840385805511336448358295104505685434439123708967269343476766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c89116d79ce228d
  have hBridge46 : q11EdgeS003G006082P04AtanPositive.hi = N3.frac (2585332944942561292854613594107330064248801055938297818803793045656873025204037480259802325828159599508207709692051217689431213154344511095896159035680611175307493924481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae595da91205036d
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2585332944940816857984554335742580667469646032129021705261317102994907465172316513515331660009915429682641617840385805511336448358295104505685434439123708967269343476766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2585332944940816857984554335742580667469646032129021705261317102994907465172316513515331660009915429682641617840385805511336448358295104505685434439123708967269343476766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P04AtanShifted.hi) = q11EdgeS003G006082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2585332944942561292854613594107330064248801055938297818803793045656873025204037480259802325828159599508207709692051217689431213154344511095896159035680611175307493924481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2585332944942561292854613594107330064248801055938297818803793045656873025204037480259802325828159599508207709692051217689431213154344511095896159035680611175307493924481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P04AtanShifted.lo) = q11EdgeS003G006082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082P04AtanValue_exact : atanI q11EdgeS003G006082P04AtanArgument = q11EdgeS003G006082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082P04AtanArgument q11EdgeS003G006082P04AtanMagnitude q11EdgeS003G006082P04AtanPositive q11EdgeS003G006082P04AtanValue
    q11EdgeS003G006082P04AtanMagnitude_exact q11EdgeS003G006082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P04AtanArgument = N3.frac (8239361544075321803179) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (0 : Int) * 1114427229050000000000 ≤ (8239361544075321803179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8239361544075321803179 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P04AtanPositive.lo = N3.frac (2585332944940816857984554335742580667469646032129021705261317102994907465172316513515331660009915429682641617840385805511336448358295104505685434439123708967269343476766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c89116d79ce228d
  have hBridge10 : q11EdgeS003G006082P04AtanPositive.hi = N3.frac (2585332944942561292854613594107330064248801055938297818803793045656873025204037480259802325828159599508207709692051217689431213154344511095896159035680611175307493924481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae595da91205036d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1579289788880 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2585332944940816857984554335742580667469646032129021705261317102994907465172316513515331660009915429682641617840385805511336448358295104505685434439123708967269343476766181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 199582844403642725411458169239897931109396473375353531654840963848238462675418970846614894490452598673602917149662023946894165044513935047156694057923751962030907857043456 rfl
  have hInt13 : (2585332944940816857984554335742580667469646032129021705261317102994907465172316513515331660009915429682641617840385805511336448358295104505685434439123708967269343476766181 : Int) * 1099511627776 < ((1579289788880 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1600342447743350811389617635125326724793907249329844874622928319304719873006326211339870717189483348089845455488594121055671646980747387341602870459452248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G006082P04AtanPositive.lo) = N3.frac (1579289788880) 1099511627776 := root129_rdn_cert (1579289788880 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1579289788882 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2585332944942561292854613594107330064248801055938297818803793045656873025204037480259802325828159599508207709692051217689431213154344511095896159035680611175307493924481563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 317683975784719398815335555837505089591308519992876558954867114824246466834979009960299405940472284405521824966354330232472047140708200671117561308623142237953751030693887 rfl
  have hInt17 : (2585332944942561292854613594107330064248801055938297818803793045656873025204037480259802325828159599508207709692051217689431213154344511095896159035680611175307493924481563 : Int) * 1099511627776 ≤ (1579289788882 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1482241316362274137985740248527719566311995202712321847322902168328711868846766172226186205739463662357926547671901814770093764884553121717642003208752857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G006082P04AtanPositive.hi) = N3.frac (1579289788882) 1099511627776 := root129_rup_cert (1579289788882 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082P04AtanValue.lo = N3.frac (98705611805) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G006082P04AtanValue.hi = N3.frac (789644894441) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1579289788880 : Int) * 68719476736 = (98705611805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082P04AtanPositive.lo) = q11EdgeS003G006082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1579289788882 : Int) * 549755813888 = (789644894441 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082P04AtanPositive.hi) = q11EdgeS003G006082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082P04 : EV := ⟨⟨((-137576580379 : Rat) / 274877906944), ((-550306319761 : Rat) / 1099511627776)⟩, ⟨((1097578518425 : Rat) / 2199023255552), ((1097578520573 : Rat) / 2199023255552)⟩, ⟨((98705611805 : Rat) / 68719476736), ((789644894441 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G006082P04AtU_exact : edge q11EdgeS003G006082P04U q11EdgeS003G006082Y = q11EdgeS003G006082P04 := by
  refine q11Edge082_exact q11EdgeS003G006082P04U q11EdgeS003G006082Y q11EdgeS003G006082P04LogArgument q11EdgeS003G006082P04AtanArgument q11EdgeS003G006082P04LogValue q11EdgeS003G006082P04AtanValue q11EdgeS003G006082P04
    q11EdgeS003G006082P04LogArgument_exact q11EdgeS003G006082P04AtanArgument_exact q11EdgeS003G006082P04LogValue_exact q11EdgeS003G006082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P04U = N3.frac (8239361544075321803179) (5047365536463761605000) := rfl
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
  have hInt18 : (0 : Int) * 5047365536463761605000 ≤ (8239361544075321803179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8239361544075321803179 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082P04LogValue.lo = N3.frac (1097578518425) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G006082P04LogValue.hi = N3.frac (1097578520573) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1097578518425 : Int) * (2199023255552 : Int) = (1097578518425 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.lo) = N3.frac (1097578518425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1097578520573 : Int) * (2199023255552 : Int) = (1097578520573 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.hi) = N3.frac (1097578520573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082P04AtanValue.lo = N3.frac (98705611805) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G006082P04AtanValue.hi = N3.frac (789644894441) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1097578518425 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1101444737127 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1101444737127) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8239361544075321803179 : Int) * (-1101444737127 : Int) * (11099274193955508010299120680960000 : Int) = (-9075201410008355647790425287926733 : Int) * 5047365536463761605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9075201410008355647790425287926733) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (541956747751733789565386752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (98705611805 : Int) * (541956747751733789565386752 : Int) = (171875346024267373336328125 : Int) * 1009473107292752321 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082P04AtanValue.lo) = N3.frac (171875346024267373336328125) (541956747751733789565386752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (541956747751733789565386752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9075201410008355647790425287926733 : Int) * 541956747751733789565386752 + (171875346024267373336328125 : Int) * 11099274193955508010299120680960000) * (11099274193955508010299120680960000 : Int) = (-5555194323431359841862425287926733 : Int) * 11099274193955508010299120680960000 * 541956747751733789565386752 := rfl
  have hBridge57 : ((q11EdgeS003G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P04AtanValue.lo)) = N3.frac (-5555194323431359841862425287926733) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1097578520573 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1101444734979 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1101444734979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8239361544075321803179 : Int) * (-1101444734979 : Int) * (11099274193955508010299120680960000 : Int) = (-9075201392310207051116634054698241 : Int) * 5047365536463761605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9075201392310207051116634054698241) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4335653982013870316523094016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (789644894441 : Int) * (4335653982013870316523094016 : Int) = (1375002768195880279236015625 : Int) * 1009473107292752321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082P04AtanValue.hi) = N3.frac (1375002768195880279236015625) (4335653982013870316523094016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4335653982013870316523094016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9075201392310207051116634054698241 : Int) * 4335653982013870316523094016 + (1375002768195880279236015625 : Int) * 11099274193955508010299120680960000) * (11099274193955508010299120680960000 : Int) = (-5555194305728753536272434054698241 : Int) * 11099274193955508010299120680960000 * 4335653982013870316523094016 := rfl
  have hBridge77 : ((q11EdgeS003G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P04AtanValue.hi)) = N3.frac (-5555194305728753536272434054698241) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11099274193955508010299120680960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-550306321516 : Int) * 11099274193955508010299120680960000 ≤ (-5555194323431359841862425287926733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5112057383428169008950938479624192 rfl
  have hInt80 : (-5555194323431359841862425287926733 : Int) * 1099511627776 < ((-550306321516 : Int)+1) * 11099274193955508010299120680960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5987216810527339001348182201335807 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P04AtanValue.lo))) = N3.frac (-550306321516) 1099511627776 := root129_rdn_cert (-550306321516 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11099274193955508010299120680960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-550306319761 : Int)-1) * 11099274193955508010299120680960000 < (-5555194305728753536272434054698241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206596122400067844922162737577983 rfl
  have hInt84 : (-5555194305728753536272434054698241 : Int) * 1099511627776 ≤ (-550306319761 : Int) * 11099274193955508010299120680960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9892678071555440165376957943382016 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P04AtanValue.hi))) = N3.frac (-550306319761) 1099511627776 := root129_rup_cert (-550306319761 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082P04.g.lo = N3.frac (-137576580379) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-550306321516 : Int) * 274877906944 = (-137576580379 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P04AtanValue.lo))) = q11EdgeS003G006082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082P04.g.hi = N3.frac (-550306319761) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-550306319761 : Int) * 1099511627776 = (-550306319761 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P04AtanValue.hi))) = q11EdgeS003G006082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082P04.l.lo = N3.frac (1097578518425) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1097578518425 : Int) * 2199023255552 = (1097578518425 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.lo) = q11EdgeS003G006082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082P04.l.hi = N3.frac (1097578520573) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1097578520573 : Int) * 2199023255552 = (1097578520573 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P04LogValue.hi) = q11EdgeS003G006082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082P04.a.lo = N3.frac (98705611805) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (98705611805 : Int) * 68719476736 = (98705611805 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G006082P04AtanValue.lo = q11EdgeS003G006082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082P04.a.hi = N3.frac (789644894441) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (789644894441 : Int) * 549755813888 = (789644894441 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G006082P04AtanValue.hi = q11EdgeS003G006082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082P04_exact : edge (q11EdgeS003G006082X - pinnedEdge 4) q11EdgeS003G006082Y = q11EdgeS003G006082P04 := by
  rw [q11EdgeS003G006082P04U_exact]
  exact q11EdgeS003G006082P04AtU_exact

end Li2Lean.P0.Q11Data
end
