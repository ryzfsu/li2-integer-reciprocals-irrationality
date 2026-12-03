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
def q11EdgeS003G006082F01U : Rat := ((19595934001118785414429 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082F01LogArgument : Rat := ((385242577425051351447780844175539069281396041 : Rat) / 25475898858682115980209165386272176025000000)
def q11EdgeS003G006082F01AtanArgument : Rat := ((19595934001118785414429 : Rat) / 1114427229050000000000)
theorem q11EdgeS003G006082F01U_exact : q11EdgeS003G006082X + frequencyEdge 1 = q11EdgeS003G006082F01U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 2 + (3 : Int) * 5047365536463761605000) * (5047365536463761605000 : Int) = (19595934001118785414429 : Int) * 5047365536463761605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G006082X + frequencyEdge 1) = N3.frac (19595934001118785414429) (5047365536463761605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082F01U = N3.frac (19595934001118785414429) (5047365536463761605000) := rfl
  have hInt9 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19595934001118785414429 : Int) * 5047365536463761605000 = (19595934001118785414429 : Int) * 5047365536463761605000 := rfl
  have hBridge12 : (q11EdgeS003G006082X + frequencyEdge 1) = q11EdgeS003G006082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082F01LogArgument_exact : q11EdgeS003G006082F01U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082F01LogArgument := by
  have hBridge1 : q11EdgeS003G006082F01U = N3.frac (19595934001118785414429) (5047365536463761605000) := rfl
  have hInt2 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19595934001118785414429 : Int) * (19595934001118785414429 : Int) * (25475898858682115980209165386272176025000000 : Int) = (384000629376203290283878344175539069281396041 : Int) * 5047365536463761605000 * 5047365536463761605000 := rfl
  have hBridge6 : (q11EdgeS003G006082F01U * q11EdgeS003G006082F01U) = N3.frac (384000629376203290283878344175539069281396041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01U ^ 2) = (q11EdgeS003G006082F01U * q11EdgeS003G006082F01U) := pow_two q11EdgeS003G006082F01U
  have hBridge8 : (q11EdgeS003G006082F01U ^ 2) = N3.frac (384000629376203290283878344175539069281396041) (25475898858682115980209165386272176025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((384000629376203290283878344175539069281396041 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 25475898858682115980209165386272176025000000) * (25475898858682115980209165386272176025000000 : Int) = (385242577425051351447780844175539069281396041 : Int) * 25475898858682115980209165386272176025000000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082F01U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (385242577425051351447780844175539069281396041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082F01LogArgument = N3.frac (385242577425051351447780844175539069281396041) (25475898858682115980209165386272176025000000) := rfl
  have hInt23 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385242577425051351447780844175539069281396041 : Int) * 25475898858682115980209165386272176025000000 = (385242577425051351447780844175539069281396041 : Int) * 25475898858682115980209165386272176025000000 := rfl
  have hBridge26 : ((q11EdgeS003G006082F01U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082F01AtanArgument_exact : q11EdgeS003G006082F01U / q11EdgeS003G006082Y = q11EdgeS003G006082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G006082F01U = N3.frac (19595934001118785414429) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19595934001118785414429 : Int) * 1009473107292752321 * (1114427229050000000000 : Int) = (19595934001118785414429 : Int) * 5047365536463761605000 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082F01U / q11EdgeS003G006082Y) = N3.frac (19595934001118785414429) (1114427229050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082F01AtanArgument = N3.frac (19595934001118785414429) (1114427229050000000000) := rfl
  have hInt10 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19595934001118785414429 : Int) * 1114427229050000000000 = (19595934001118785414429 : Int) * 1114427229050000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082F01U / q11EdgeS003G006082Y) = q11EdgeS003G006082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082F01LogK : Int := 4
def q11EdgeS003G006082F01LogDown : Rat := ((1039165231575 : Rat) / 1099511627776)
def q11EdgeS003G006082F01LogUp : Rat := ((129895653947 : Rat) / 137438953472)
def q11EdgeS003G006082F01LogY : Rat := ((-60346396201 : Rat) / 2138676859351)
theorem q11EdgeS003G006082F01LogK_exact : logRed q11EdgeS003G006082F01LogArgument = q11EdgeS003G006082F01LogK := by
  have hBridge1 : q11EdgeS003G006082F01LogArgument = N3.frac (385242577425051351447780844175539069281396041) (25475898858682115980209165386272176025000000) := rfl
  have hInt2 : (25475898858682115980209165386272176025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3735963252190630820742191294173653617418439 : Int) * 385242577425051351447780844175539069281396041 + (56494654827407693074106539140028025961328335 : Int) * 25475898858682115980209165386272176025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082F01LogArgument.num = (385242577425051351447780844175539069281396041 : Int) ∧ q11EdgeS003G006082F01LogArgument.den = (25475898858682115980209165386272176025000000 : Nat) := N3.canonical hInt2 (-3735963252190630820742191294173653617418439) (56494654827407693074106539140028025961328335) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 385242577425051351447780844175539069281396041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (385242577425051351447780844175539069281396041 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 385242577425051351447780844175539069281396041 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25475898858682115980209165386272176025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25475898858682115980209165386272176025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25475898858682115980209165386272176025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (407614381738913855683346646180354816400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (385242577425051351447780844175539069281396041 : Int) * 1 * (407614381738913855683346646180354816400000000 : Int) = (385242577425051351447780844175539069281396041 : Int) * 25475898858682115980209165386272176025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082F01LogArgument / pow2z (4 : Int)) = N3.frac (385242577425051351447780844175539069281396041) (407614381738913855683346646180354816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (407614381738913855683346646180354816400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407614381738913855683346646180354816399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (385242577425051351447780844175539069281396041 : Int) * 3 ≤ (4 : Int) * 407614381738913855683346646180354816400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 474729794680501368390044052194802057755811877 rfl
  have hBridge42 : (q11EdgeS003G006082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (407614381738913855683346646180354816400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407614381738913855683346646180354816399999999 rfl
  have hInt45 : (2 : Int) * 407614381738913855683346646180354816400000000 ≤ (385242577425051351447780844175539069281396041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340498968797326342976649240165907575044188123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G006082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G006082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 385242577425051351447780844175539069281396041 : Int) - (Nat.log2 25475898858682115980209165386272176025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G006082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G006082F01LogDown_exact : rdn (q11EdgeS003G006082F01LogArgument / pow2z q11EdgeS003G006082F01LogK) = q11EdgeS003G006082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G006082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F01LogArgument = N3.frac (385242577425051351447780844175539069281396041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407614381738913855683346646180354816400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385242577425051351447780844175539069281396041 : Int) * 1 * (407614381738913855683346646180354816400000000 : Int) = (385242577425051351447780844175539069281396041 : Int) * 25475898858682115980209165386272176025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F01LogArgument / pow2z q11EdgeS003G006082F01LogK) = N3.frac (385242577425051351447780844175539069281396041) (407614381738913855683346646180354816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (407614381738913855683346646180354816400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1039165231575 : Int) * 407614381738913855683346646180354816400000000 ≤ (385242577425051351447780844175539069281396041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221054040577122793350368747899191803632034816 rfl
  have hInt18 : (385242577425051351447780844175539069281396041 : Int) * 1099511627776 < ((1039165231575 : Int)+1) * 407614381738913855683346646180354816400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186560341161791062332977898281163012767965183 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082F01LogArgument / pow2z q11EdgeS003G006082F01LogK)) = N3.frac (1039165231575) 1099511627776 := root129_rdn_cert (1039165231575 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082F01LogDown = N3.frac (1039165231575) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039165231575 : Int) * 1099511627776 = (1039165231575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082F01LogArgument / pow2z q11EdgeS003G006082F01LogK)) = q11EdgeS003G006082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082F01LogUp_exact : rup (q11EdgeS003G006082F01LogArgument / pow2z q11EdgeS003G006082F01LogK) = q11EdgeS003G006082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G006082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F01LogArgument = N3.frac (385242577425051351447780844175539069281396041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407614381738913855683346646180354816400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385242577425051351447780844175539069281396041 : Int) * 1 * (407614381738913855683346646180354816400000000 : Int) = (385242577425051351447780844175539069281396041 : Int) * 25475898858682115980209165386272176025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F01LogArgument / pow2z q11EdgeS003G006082F01LogK) = N3.frac (385242577425051351447780844175539069281396041) (407614381738913855683346646180354816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (407614381738913855683346646180354816400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1039165231576 : Int)-1) * 407614381738913855683346646180354816400000000 < (385242577425051351447780844175539069281396041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221054040577122793350368747899191803632034815 rfl
  have hInt18 : (385242577425051351447780844175539069281396041 : Int) * 1099511627776 ≤ (1039165231576 : Int) * 407614381738913855683346646180354816400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186560341161791062332977898281163012767965184 rfl
  have hBridge19 : (rup (q11EdgeS003G006082F01LogArgument / pow2z q11EdgeS003G006082F01LogK)) = N3.frac (1039165231576) 1099511627776 := root129_rup_cert (1039165231576 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082F01LogUp = N3.frac (129895653947) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039165231576 : Int) * 137438953472 = (129895653947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082F01LogArgument / pow2z q11EdgeS003G006082F01LogK)) = q11EdgeS003G006082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082F01LogY_exact : logCoordinate q11EdgeS003G006082F01LogDown = q11EdgeS003G006082F01LogY := by
  have hBridge1 : q11EdgeS003G006082F01LogDown = N3.frac (1039165231575) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1039165231575 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-60346396201 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082F01LogDown - (1 : Rat)) = N3.frac (-60346396201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1039165231575 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2138676859351 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082F01LogDown + (1 : Rat)) = N3.frac (2138676859351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-60346396201 : Int) * 1099511627776 * (2138676859351 : Int) = (-60346396201 : Int) * 1099511627776 * (2138676859351 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082F01LogDown - (1 : Rat)) / (q11EdgeS003G006082F01LogDown + (1 : Rat))) = N3.frac (-60346396201) (2138676859351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082F01LogDown = ((q11EdgeS003G006082F01LogDown - (1 : Rat)) / (q11EdgeS003G006082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082F01LogDown = N3.frac (-60346396201) (2138676859351) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt23 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-60346396201 : Int) * 2138676859351 = (-60346396201 : Int) * 2138676859351 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082F01LogDown = q11EdgeS003G006082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082F01LogH0 : Rat := ((991224896063320391631796705925339511210148597681705954967298338042897419206052989263022265813903931613920291098401322607856244 : Rat) / 990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495)
def q11EdgeS003G006082F01LogH1 : Rat := ((72252493902074023669833185717355388869009894781404171120054579576587813805080291892896780447333558149 : Rat) / 216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495)
def q11EdgeS003G006082F01LogH2 : Rat := ((9478798330573954403360181484943784595326131209828978105969917049256779924384 : Rat) / 47367037259999081663107406275889301996471280662394206670725945218241128082495)
def q11EdgeS003G006082F01LogH3 : Rat := ((2072454029183246311171814888380378792924803754207439 : Rat) / 14498194310633052243991844499224067117860983937623893)
def q11EdgeS003G006082F01LogH4 : Rat := ((50346100983768060002644820 : Rat) / 452819932163622246577978899)
def q11EdgeS003G006082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082F01LogP1 : Rat := ((3641687534448067232401 : Rat) / 4573938708723457036141201)
def q11EdgeS003G006082F01LogP2 : Rat := ((13261888098554442865457969423019491744224801 : Rat) / 20920915311158805546885778498158827009900409722401)
def q11EdgeS003G006082F01LogP3 : Rat := ((48295652571750895500184575992311488084721000781843208759254977201 : Rat) / 95690984363634508410317992476544044437315718509887286203486758016648743601)
def q11EdgeS003G006082F01LogP4 : Rat := ((175877675938579976081183526911837493552660681136081493915701901320612571063136423489601 : Rat) / 437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801)
def q11EdgeS003G006082F01LogP5 : Rat := ((640491540053223472055783701865684797900468903086822286547404044340175008606373522053653215841617006673762001 : Rat) / 2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001)
def q11EdgeS003G006082F01LogP6 : Rat := ((2332470057331268886429646941047443836067486864753816957459333956081820488058789672492707135325255105859800706061522020491029794401 : Rat) / 9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201)
theorem q11EdgeS003G006082F01LogH6_exact : hsum (q11EdgeS003G006082F01LogY ^ 2) 6 0 = q11EdgeS003G006082F01LogH6 := by
  have hBridge1 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt2 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge6 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge8 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082F01LogH5_exact : hsum (q11EdgeS003G006082F01LogY ^ 2) 5 1 = q11EdgeS003G006082F01LogH5 := by
  have hBridge1 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt2 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge6 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge8 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3641687534448067232401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4573938708723457036141201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH6)) = q11EdgeS003G006082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 5 0 q11EdgeS003G006082F01LogH6 q11EdgeS003G006082F01LogH5 q11EdgeS003G006082F01LogH6_exact hBridge32
theorem q11EdgeS003G006082F01LogH4_exact : hsum (q11EdgeS003G006082F01LogY ^ 2) 4 2 = q11EdgeS003G006082F01LogH4 := by
  have hBridge1 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt2 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge6 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge8 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F01LogH4 = N3.frac (50346100983768060002644820) (452819932163622246577978899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50313325795958027397553211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3641687534448067232401 : Int) * (1 : Int) * (50313325795958027397553211 : Int) = (3641687534448067232401 : Int) * 4573938708723457036141201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH5) = N3.frac (3641687534448067232401) (50313325795958027397553211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50313325795958027397553211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (452819932163622246577978899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50313325795958027397553211 + (3641687534448067232401 : Int) * 9) * (452819932163622246577978899 : Int) = (50346100983768060002644820 : Int) * 9 * 50313325795958027397553211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH5)) = N3.frac (50346100983768060002644820) (452819932163622246577978899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (452819932163622246577978899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (452819932163622246577978899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50346100983768060002644820 : Int) * 452819932163622246577978899 = (50346100983768060002644820 : Int) * 452819932163622246577978899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH5)) = q11EdgeS003G006082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 4 1 q11EdgeS003G006082F01LogH5 q11EdgeS003G006082F01LogH4 q11EdgeS003G006082F01LogH5_exact hBridge32
theorem q11EdgeS003G006082F01LogH3_exact : hsum (q11EdgeS003G006082F01LogY ^ 2) 3 3 = q11EdgeS003G006082F01LogH3 := by
  have hBridge1 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt2 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge6 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge8 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F01LogH3 = N3.frac (2072454029183246311171814888380378792924803754207439) (14498194310633052243991844499224067117860983937623893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F01LogH4 = N3.frac (50346100983768060002644820) (452819932163622246577978899) := rfl
  have hInt19 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (452819932163622246577978899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2071170615804721749141692071317723873980140562517699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3641687534448067232401 : Int) * (50346100983768060002644820 : Int) * (2071170615804721749141692071317723873980140562517699 : Int) = (183344768360651718588973866093559849237598812820 : Int) * 4573938708723457036141201 * 452819932163622246577978899 := rfl
  have hBridge23 : ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH4) = N3.frac (183344768360651718588973866093559849237598812820) (2071170615804721749141692071317723873980140562517699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2071170615804721749141692071317723873980140562517699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14498194310633052243991844499224067117860983937623893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2071170615804721749141692071317723873980140562517699 + (183344768360651718588973866093559849237598812820 : Int) * 7) * (14498194310633052243991844499224067117860983937623893 : Int) = (2072454029183246311171814888380378792924803754207439 : Int) * 7 * 2071170615804721749141692071317723873980140562517699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH4)) = N3.frac (2072454029183246311171814888380378792924803754207439) (14498194310633052243991844499224067117860983937623893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14498194310633052243991844499224067117860983937623893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14498194310633052243991844499224067117860983937623893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2072454029183246311171814888380378792924803754207439 : Int) * 14498194310633052243991844499224067117860983937623893 = (2072454029183246311171814888380378792924803754207439 : Int) * 14498194310633052243991844499224067117860983937623893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH4)) = q11EdgeS003G006082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 3 2 q11EdgeS003G006082F01LogH4 q11EdgeS003G006082F01LogH3 q11EdgeS003G006082F01LogH4_exact hBridge32
theorem q11EdgeS003G006082F01LogH2_exact : hsum (q11EdgeS003G006082F01LogY ^ 2) 2 4 = q11EdgeS003G006082F01LogH2 := by
  have hBridge1 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt2 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge6 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge8 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F01LogH2 = N3.frac (9478798330573954403360181484943784595326131209828978105969917049256779924384) (47367037259999081663107406275889301996471280662394206670725945218241128082495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F01LogH3 = N3.frac (2072454029183246311171814888380378792924803754207439) (14498194310633052243991844499224067117860983937623893) := rfl
  have hInt19 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14498194310633052243991844499224067117860983937623893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9473407451999816332621481255177860399294256132478841334145189043648225616499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3641687534448067232401 : Int) * (2072454029183246311171814888380378792924803754207439 : Int) * (9473407451999816332621481255177860399294256132478841334145189043648225616499 : Int) = (1078175714827614147740045953184839206375015470027354364945601121710861577 : Int) * 4573938708723457036141201 * 14498194310633052243991844499224067117860983937623893 := rfl
  have hBridge23 : ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH3) = N3.frac (1078175714827614147740045953184839206375015470027354364945601121710861577) (9473407451999816332621481255177860399294256132478841334145189043648225616499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9473407451999816332621481255177860399294256132478841334145189043648225616499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47367037259999081663107406275889301996471280662394206670725945218241128082495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9473407451999816332621481255177860399294256132478841334145189043648225616499 + (1078175714827614147740045953184839206375015470027354364945601121710861577 : Int) * 5) * (47367037259999081663107406275889301996471280662394206670725945218241128082495 : Int) = (9478798330573954403360181484943784595326131209828978105969917049256779924384 : Int) * 5 * 9473407451999816332621481255177860399294256132478841334145189043648225616499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH3)) = N3.frac (9478798330573954403360181484943784595326131209828978105969917049256779924384) (47367037259999081663107406275889301996471280662394206670725945218241128082495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47367037259999081663107406275889301996471280662394206670725945218241128082495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47367037259999081663107406275889301996471280662394206670725945218241128082495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9478798330573954403360181484943784595326131209828978105969917049256779924384 : Int) * 47367037259999081663107406275889301996471280662394206670725945218241128082495 = (9478798330573954403360181484943784595326131209828978105969917049256779924384 : Int) * 47367037259999081663107406275889301996471280662394206670725945218241128082495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH3)) = q11EdgeS003G006082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 2 3 q11EdgeS003G006082F01LogH3 q11EdgeS003G006082F01LogH2 q11EdgeS003G006082F01LogH3_exact hBridge32
theorem q11EdgeS003G006082F01LogH1_exact : hsum (q11EdgeS003G006082F01LogY ^ 2) 1 5 = q11EdgeS003G006082F01LogH1 := by
  have hBridge1 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt2 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge6 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge8 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F01LogH1 = N3.frac (72252493902074023669833185717355388869009894781404171120054579576587813805080291892896780447333558149) (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F01LogH2 = N3.frac (9478798330573954403360181484943784595326131209828978105969917049256779924384) (47367037259999081663107406275889301996471280662394206670725945218241128082495) := rfl
  have hInt19 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47367037259999081663107406275889301996471280662394206670725945218241128082495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3641687534448067232401 : Int) * (9478798330573954403360181484943784595326131209828978105969917049256779924384 : Int) * (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 : Int) = (34518821721998319750268671477065352784304250705977005211652237925764443043634705203759876934765984 : Int) * 4573938708723457036141201 * 47367037259999081663107406275889301996471280662394206670725945218241128082495 := rfl
  have hBridge23 : ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH2) = N3.frac (34518821721998319750268671477065352784304250705977005211652237925764443043634705203759876934765984) (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 + (34518821721998319750268671477065352784304250705977005211652237925764443043634705203759876934765984 : Int) * 3) * (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 : Int) = (72252493902074023669833185717355388869009894781404171120054579576587813805080291892896780447333558149 : Int) * 3 * 216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH2)) = N3.frac (72252493902074023669833185717355388869009894781404171120054579576587813805080291892896780447333558149) (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72252493902074023669833185717355388869009894781404171120054579576587813805080291892896780447333558149 : Int) * 216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 = (72252493902074023669833185717355388869009894781404171120054579576587813805080291892896780447333558149 : Int) * 216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH2)) = q11EdgeS003G006082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 1 4 q11EdgeS003G006082F01LogH2 q11EdgeS003G006082F01LogH1 q11EdgeS003G006082F01LogH2_exact hBridge32
theorem q11EdgeS003G006082F01LogH0_exact : hsum (q11EdgeS003G006082F01LogY ^ 2) 0 6 = q11EdgeS003G006082F01LogH0 := by
  have hBridge1 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt2 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge6 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge8 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F01LogH0 = N3.frac (991224896063320391631796705925339511210148597681705954967298338042897419206052989263022265813903931613920291098401322607856244) (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F01LogH1 = N3.frac (72252493902074023669833185717355388869009894781404171120054579576587813805080291892896780447333558149) (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495) := rfl
  have hInt19 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3641687534448067232401 : Int) * (72252493902074023669833185717355388869009894781404171120054579576587813805080291892896780447333558149 : Int) * (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 : Int) = (263121006375967963720424881185976288009716163671571610055293559678031107569221325002228895765829060176877492705914230385749 : Int) * 4573938708723457036141201 * 216653925241056076050248751137634970548676771592094582344528782015986148086109971563079061711196376495 := rfl
  have hBridge23 : ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH1) = N3.frac (263121006375967963720424881185976288009716163671571610055293559678031107569221325002228895765829060176877492705914230385749) (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 + (263121006375967963720424881185976288009716163671571610055293559678031107569221325002228895765829060176877492705914230385749 : Int) * 1) * (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 : Int) = (991224896063320391631796705925339511210148597681705954967298338042897419206052989263022265813903931613920291098401322607856244 : Int) * 1 * 990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH1)) = N3.frac (991224896063320391631796705925339511210148597681705954967298338042897419206052989263022265813903931613920291098401322607856244) (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (991224896063320391631796705925339511210148597681705954967298338042897419206052989263022265813903931613920291098401322607856244 : Int) * 990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 = (991224896063320391631796705925339511210148597681705954967298338042897419206052989263022265813903931613920291098401322607856244 : Int) * 990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082F01LogY ^ 2) * q11EdgeS003G006082F01LogH1)) = q11EdgeS003G006082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 0 5 q11EdgeS003G006082F01LogH1 q11EdgeS003G006082F01LogH0 q11EdgeS003G006082F01LogH1_exact hBridge32
theorem q11EdgeS003G006082F01LogP0_exact : (q11EdgeS003G006082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082F01LogP0 := by
  have hBridge1 : q11EdgeS003G006082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082F01LogP1_exact : (q11EdgeS003G006082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082F01LogP1 := by
  have hBridge1 : q11EdgeS003G006082F01LogP1 = N3.frac (3641687534448067232401) (4573938708723457036141201) := rfl
  have hBridge2 : q11EdgeS003G006082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt4 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge8 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge10 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3641687534448067232401 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 1 * 4573938708723457036141201 := rfl
  have hBridge15 : (q11EdgeS003G006082F01LogP0 * (q11EdgeS003G006082F01LogY ^ 2)) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3641687534448067232401 : Int) * 4573938708723457036141201 = (3641687534448067232401 : Int) * 4573938708723457036141201 := rfl
  have hBridge19 : (q11EdgeS003G006082F01LogP0 * (q11EdgeS003G006082F01LogY ^ 2)) = q11EdgeS003G006082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 0 q11EdgeS003G006082F01LogP0 q11EdgeS003G006082F01LogP1 q11EdgeS003G006082F01LogP0_exact hBridge19
theorem q11EdgeS003G006082F01LogP2_exact : (q11EdgeS003G006082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082F01LogP2 := by
  have hBridge1 : q11EdgeS003G006082F01LogP2 = N3.frac (13261888098554442865457969423019491744224801) (20920915311158805546885778498158827009900409722401) := rfl
  have hBridge2 : q11EdgeS003G006082F01LogP1 = N3.frac (3641687534448067232401) (4573938708723457036141201) := rfl
  have hBridge3 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt4 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge8 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge10 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge9.trans hBridge8
  have hInt11 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20920915311158805546885778498158827009900409722401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3641687534448067232401 : Int) * (3641687534448067232401 : Int) * (20920915311158805546885778498158827009900409722401 : Int) = (13261888098554442865457969423019491744224801 : Int) * 4573938708723457036141201 * 4573938708723457036141201 := rfl
  have hBridge15 : (q11EdgeS003G006082F01LogP1 * (q11EdgeS003G006082F01LogY ^ 2)) = N3.frac (13261888098554442865457969423019491744224801) (20920915311158805546885778498158827009900409722401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20920915311158805546885778498158827009900409722401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20920915311158805546885778498158827009900409722401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13261888098554442865457969423019491744224801 : Int) * 20920915311158805546885778498158827009900409722401 = (13261888098554442865457969423019491744224801 : Int) * 20920915311158805546885778498158827009900409722401 := rfl
  have hBridge19 : (q11EdgeS003G006082F01LogP1 * (q11EdgeS003G006082F01LogY ^ 2)) = q11EdgeS003G006082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 1 q11EdgeS003G006082F01LogP1 q11EdgeS003G006082F01LogP2 q11EdgeS003G006082F01LogP1_exact hBridge19
theorem q11EdgeS003G006082F01LogP3_exact : (q11EdgeS003G006082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082F01LogP3 := by
  have hBridge1 : q11EdgeS003G006082F01LogP3 = N3.frac (48295652571750895500184575992311488084721000781843208759254977201) (95690984363634508410317992476544044437315718509887286203486758016648743601) := rfl
  have hBridge2 : q11EdgeS003G006082F01LogP2 = N3.frac (13261888098554442865457969423019491744224801) (20920915311158805546885778498158827009900409722401) := rfl
  have hBridge3 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt4 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge8 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge10 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge9.trans hBridge8
  have hInt11 : (20920915311158805546885778498158827009900409722401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95690984363634508410317992476544044437315718509887286203486758016648743601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13261888098554442865457969423019491744224801 : Int) * (3641687534448067232401 : Int) * (95690984363634508410317992476544044437315718509887286203486758016648743601 : Int) = (48295652571750895500184575992311488084721000781843208759254977201 : Int) * 20920915311158805546885778498158827009900409722401 * 4573938708723457036141201 := rfl
  have hBridge15 : (q11EdgeS003G006082F01LogP2 * (q11EdgeS003G006082F01LogY ^ 2)) = N3.frac (48295652571750895500184575992311488084721000781843208759254977201) (95690984363634508410317992476544044437315718509887286203486758016648743601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95690984363634508410317992476544044437315718509887286203486758016648743601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95690984363634508410317992476544044437315718509887286203486758016648743601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48295652571750895500184575992311488084721000781843208759254977201 : Int) * 95690984363634508410317992476544044437315718509887286203486758016648743601 = (48295652571750895500184575992311488084721000781843208759254977201 : Int) * 95690984363634508410317992476544044437315718509887286203486758016648743601 := rfl
  have hBridge19 : (q11EdgeS003G006082F01LogP2 * (q11EdgeS003G006082F01LogY ^ 2)) = q11EdgeS003G006082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 2 q11EdgeS003G006082F01LogP2 q11EdgeS003G006082F01LogP3 q11EdgeS003G006082F01LogP2_exact hBridge19
theorem q11EdgeS003G006082F01LogP4_exact : (q11EdgeS003G006082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082F01LogP4 := by
  have hBridge1 : q11EdgeS003G006082F01LogP4 = N3.frac (175877675938579976081183526911837493552660681136081493915701901320612571063136423489601) (437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801) := rfl
  have hBridge2 : q11EdgeS003G006082F01LogP3 = N3.frac (48295652571750895500184575992311488084721000781843208759254977201) (95690984363634508410317992476544044437315718509887286203486758016648743601) := rfl
  have hBridge3 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt4 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge8 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge10 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge9.trans hBridge8
  have hInt11 : (95690984363634508410317992476544044437315718509887286203486758016648743601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48295652571750895500184575992311488084721000781843208759254977201 : Int) * (3641687534448067232401 : Int) * (437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801 : Int) = (175877675938579976081183526911837493552660681136081493915701901320612571063136423489601 : Int) * 95690984363634508410317992476544044437315718509887286203486758016648743601 * 4573938708723457036141201 := rfl
  have hBridge15 : (q11EdgeS003G006082F01LogP3 * (q11EdgeS003G006082F01LogY ^ 2)) = N3.frac (175877675938579976081183526911837493552660681136081493915701901320612571063136423489601) (437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175877675938579976081183526911837493552660681136081493915701901320612571063136423489601 : Int) * 437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801 = (175877675938579976081183526911837493552660681136081493915701901320612571063136423489601 : Int) * 437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801 := rfl
  have hBridge19 : (q11EdgeS003G006082F01LogP3 * (q11EdgeS003G006082F01LogY ^ 2)) = q11EdgeS003G006082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 3 q11EdgeS003G006082F01LogP3 q11EdgeS003G006082F01LogP4 q11EdgeS003G006082F01LogP3_exact hBridge19
theorem q11EdgeS003G006082F01LogP5_exact : (q11EdgeS003G006082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082F01LogP5 := by
  have hBridge1 : q11EdgeS003G006082F01LogP5 = N3.frac (640491540053223472055783701865684797900468903086822286547404044340175008606373522053653215841617006673762001) (2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001) := rfl
  have hBridge2 : q11EdgeS003G006082F01LogP4 = N3.frac (175877675938579976081183526911837493552660681136081493915701901320612571063136423489601) (437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801) := rfl
  have hBridge3 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt4 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge8 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge10 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge9.trans hBridge8
  have hInt11 : (437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175877675938579976081183526911837493552660681136081493915701901320612571063136423489601 : Int) * (3641687534448067232401 : Int) * (2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001 : Int) = (640491540053223472055783701865684797900468903086822286547404044340175008606373522053653215841617006673762001 : Int) * 437684697456678941515654042702292869795306609276958752211169256597951814315373679925412245881204801 * 4573938708723457036141201 := rfl
  have hBridge15 : (q11EdgeS003G006082F01LogP4 * (q11EdgeS003G006082F01LogY ^ 2)) = N3.frac (640491540053223472055783701865684797900468903086822286547404044340175008606373522053653215841617006673762001) (2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (640491540053223472055783701865684797900468903086822286547404044340175008606373522053653215841617006673762001 : Int) * 2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001 = (640491540053223472055783701865684797900468903086822286547404044340175008606373522053653215841617006673762001 : Int) * 2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001 := rfl
  have hBridge19 : (q11EdgeS003G006082F01LogP4 * (q11EdgeS003G006082F01LogY ^ 2)) = q11EdgeS003G006082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 4 q11EdgeS003G006082F01LogP4 q11EdgeS003G006082F01LogP5 q11EdgeS003G006082F01LogP4_exact hBridge19
theorem q11EdgeS003G006082F01LogP6_exact : (q11EdgeS003G006082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082F01LogP6 := by
  have hBridge1 : q11EdgeS003G006082F01LogP6 = N3.frac (2332470057331268886429646941047443836067486864753816957459333956081820488058789672492707135325255105859800706061522020491029794401) (9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201) := rfl
  have hBridge2 : q11EdgeS003G006082F01LogP5 = N3.frac (640491540053223472055783701865684797900468903086822286547404044340175008606373522053653215841617006673762001) (2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001) := rfl
  have hBridge3 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hInt4 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge8 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge10 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge9.trans hBridge8
  have hInt11 : (2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (640491540053223472055783701865684797900468903086822286547404044340175008606373522053653215841617006673762001 : Int) * (3641687534448067232401 : Int) * (9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201 : Int) = (2332470057331268886429646941047443836067486864753816957459333956081820488058789672492707135325255105859800706061522020491029794401 : Int) * 2001942979913019037713285416250815222064927033369766431024733423198423006259563167551555630137652732431804875971101835106001 * 4573938708723457036141201 := rfl
  have hBridge15 : (q11EdgeS003G006082F01LogP5 * (q11EdgeS003G006082F01LogY ^ 2)) = N3.frac (2332470057331268886429646941047443836067486864753816957459333956081820488058789672492707135325255105859800706061522020491029794401) (9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2332470057331268886429646941047443836067486864753816957459333956081820488058789672492707135325255105859800706061522020491029794401 : Int) * 9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201 = (2332470057331268886429646941047443836067486864753816957459333956081820488058789672492707135325255105859800706061522020491029794401 : Int) * 9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201 := rfl
  have hBridge19 : (q11EdgeS003G006082F01LogP5 * (q11EdgeS003G006082F01LogY ^ 2)) = q11EdgeS003G006082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01LogY ^ 2) 5 q11EdgeS003G006082F01LogP5 q11EdgeS003G006082F01LogP6 q11EdgeS003G006082F01LogP5_exact hBridge19
def q11EdgeS003G006082F01LogPositive : QI := ⟨((2986427891637 : Rat) / 1099511627776), ((2986427891639 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082F01LogPositive_exact : logPos q11EdgeS003G006082F01LogArgument q11EdgeS003G006082F01LogK = q11EdgeS003G006082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082F01LogArgument q11EdgeS003G006082F01LogK q11EdgeS003G006082F01LogDown q11EdgeS003G006082F01LogUp q11EdgeS003G006082F01LogY q11EdgeS003G006082F01LogH0 q11EdgeS003G006082F01LogP6 q11EdgeS003G006082F01LogPositive
    q11EdgeS003G006082F01LogDown_exact q11EdgeS003G006082F01LogUp_exact q11EdgeS003G006082F01LogY_exact q11EdgeS003G006082F01LogH0_exact q11EdgeS003G006082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F01LogDown = N3.frac (1039165231575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082F01LogUp = N3.frac (129895653947) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G006082F01LogY = N3.frac (-60346396201) (2138676859351) := rfl
  have hBridge7 : q11EdgeS003G006082F01LogH0 = N3.frac (991224896063320391631796705925339511210148597681705954967298338042897419206052989263022265813903931613920291098401322607856244) (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495) := rfl
  have hBridge8 : q11EdgeS003G006082F01LogP6 = N3.frac (2332470057331268886429646941047443836067486864753816957459333956081820488058789672492707135325255105859800706061522020491029794401) (9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1039165231575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039165231574 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2138676859351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2138676859350 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-60346396201 : Int) * 1 < (0 : Int) * 2138676859351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60346396200 rfl
  have hBridge16 : q11EdgeS003G006082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G006082F01LogY) = N3.frac (60346396201) (2138676859351) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-60346396201) (2138676859351))
  have hInt18 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-60346396201 : Int) * (991224896063320391631796705925339511210148597681705954967298338042897419206052989263022265813903931613920291098401322607856244 : Int) * (2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745 : Int) = (-59816850302132177537014888925257222468927308247784777648037649506105518593408860547466740651490584391725243253457379691796111455675729044 : Int) * 2138676859351 * 990961775056944423668076281044153534922138881518034383357243044483219388098483767938020036918138102553743413605695408377470495 := rfl
  have hBridge22 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogH0) = N3.frac (-59816850302132177537014888925257222468927308247784777648037649506105518593408860547466740651490584391725243253457379691796111455675729044) (2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-59816850302132177537014888925257222468927308247784777648037649506105518593408860547466740651490584391725243253457379691796111455675729044 : Int) * (2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745 : Int) = (-119633700604264355074029777850514444937854616495569555296075299012211037186817721094933481302981168783450486506914759383592222911351458088 : Int) * 1 * 2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogH0)) = N3.frac (-119633700604264355074029777850514444937854616495569555296075299012211037186817721094933481302981168783450486506914759383592222911351458088) (2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19583360318042046768345770437031102998190437692402116283452228642022792542322316607404797911355652925909895584272008933857102022475575358926452440996907316626551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60346396201 : Int) * (2332470057331268886429646941047443836067486864753816957459333956081820488058789672492707135325255105859800706061522020491029794401 : Int) * (19583360318042046768345770437031102998190437692402116283452228642022792542322316607404797911355652925909895584272008933857102022475575358926452440996907316626551 : Int) = (140756162206681936926547546616996735669623856114797140441873329259286272745754910956771936071397567619613730166888150129637724539418317470601 : Int) * 2138676859351 * 9156764488481343984509264612783819866965380074324387627071794385988908627752730399306943425060417593321745016840843104173675492558651779491838447201 := rfl
  have hBridge32 : ((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) = N3.frac (140756162206681936926547546616996735669623856114797140441873329259286272745754910956771936071397567619613730166888150129637724539418317470601) (19583360318042046768345770437031102998190437692402116283452228642022792542322316607404797911355652925909895584272008933857102022475575358926452440996907316626551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2138676859351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-60346396201 : Int) * (-60346396201 : Int) * (4573938708723457036141201 : Int) = (3641687534448067232401 : Int) * 2138676859351 * 2138676859351 := rfl
  have hBridge37 : (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) = N3.frac (3641687534448067232401) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G006082F01LogY ^ 2) = (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogY) := pow_two q11EdgeS003G006082F01LogY
  have hBridge39 : (q11EdgeS003G006082F01LogY ^ 2) = N3.frac (3641687534448067232401) (4573938708723457036141201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4573938708723457036141201 - (3641687534448067232401 : Int) * 1) * (4573938708723457036141201 : Int) = (4570297021189008968908800 : Int) * 1 * 4573938708723457036141201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2)) = N3.frac (4570297021189008968908800) (4573938708723457036141201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19583360318042046768345770437031102998190437692402116283452228642022792542322316607404797911355652925909895584272008933857102022475575358926452440996907316626551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4573938708723457036141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19567768399633345045099322495065018966125111230260219780359112637069215559850508030500785240095171540543685560080285445753819616877738106555278725071533558988800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4570297021189008968908800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (140756162206681936926547546616996735669623856114797140441873329259286272745754910956771936071397567619613730166888150129637724539418317470601 : Int) * 4573938708723457036141201 * (19567768399633345045099322495065018966125111230260219780359112637069215559850508030500785240095171540543685560080285445753819616877738106555278725071533558988800 : Int) = (140756162206681936926547546616996735669623856114797140441873329259286272745754910956771936071397567619613730166888150129637724539418317470601 : Int) * 19583360318042046768345770437031102998190437692402116283452228642022792542322316607404797911355652925909895584272008933857102022475575358926452440996907316626551 * (4570297021189008968908800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) / ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2))) = N3.frac (140756162206681936926547546616996735669623856114797140441873329259286272745754910956771936071397567619613730166888150129637724539418317470601) (19567768399633345045099322495065018966125111230260219780359112637069215559850508030500785240095171540543685560080285445753819616877738106555278725071533558988800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19567768399633345045099322495065018966125111230260219780359112637069215559850508030500785240095171540543685560080285445753819616877738106555278725071533558988800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9783884199816672522549661247532509483062555615130109890179556318534607779925254015250392620047585770271842780040142722876909808438869053277639362535766779494400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (140756162206681936926547546616996735669623856114797140441873329259286272745754910956771936071397567619613730166888150129637724539418317470601 : Int) * (9783884199816672522549661247532509483062555615130109890179556318534607779925254015250392620047585770271842780040142722876909808438869053277639362535766779494400 : Int) = (140756162206681936926547546616996735669623856114797140441873329259286272745754910956771936071397567619613730166888150129637724539418317470601 : Int) * 1 * 19567768399633345045099322495065018966125111230260219780359112637069215559850508030500785240095171540543685560080285445753819616877738106555278725071533558988800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) / ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2)))) = N3.frac (140756162206681936926547546616996735669623856114797140441873329259286272745754910956771936071397567619613730166888150129637724539418317470601) (9783884199816672522549661247532509483062555615130109890179556318534607779925254015250392620047585770271842780040142722876909808438869053277639362535766779494400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G006082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G006082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G006082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G006082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((129895653947 : Int) * 1099511627776 - (1039165231575 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G006082F01LogUp - q11EdgeS003G006082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1039165231575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1039165231575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1039165231575 : Int) = (1 : Int) * 1099511627776 * (1039165231575 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G006082F01LogUp - q11EdgeS003G006082F01LogDown) / q11EdgeS003G006082F01LogDown) = N3.frac (1) (1039165231575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9783884199816672522549661247532509483062555615130109890179556318534607779925254015250392620047585770271842780040142722876909808438869053277639362535766779494400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-119633700604264355074029777850514444937854616495569555296075299012211037186817721094933481302981168783450486506914759383592222911351458088 : Int) * 9783884199816672522549661247532509483062555615130109890179556318534607779925254015250392620047585770271842780040142722876909808438869053277639362535766779494400 - (140756162206681936926547546616996735669623856114797140441873329259286272745754910956771936071397567619613730166888150129637724539418317470601 : Int) * 2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745) * (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 : Int) = (-18225384850182904147620973934033214879276693688965667311275366110358175116178350214535472969137218273936849437919329692645020372942733337501440330078949086342313 : Int) * 2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745 * 9783884199816672522549661247532509483062555615130109890179556318534607779925254015250392620047585770271842780040142722876909808438869053277639362535766779494400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) / ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2))))) = N3.frac (-18225384850182904147620973934033214879276693688965667311275366110358175116178350214535472969137218273936849437919329692645020372942733337501440330078949086342313) (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G006082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18225384850182904147620973934033214879276693688965667311275366110358175116178350214535472969137218273936849437919329692645020372942733337501440330078949086342313 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200) * (6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000 : Int) = (16726594655790385256532080757018165697928253940400447639548785822894871692617396754532820911458750801168962283133531044334027581746584547401203680370351981676787993969441743547 : Int) * 322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) / ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2))))) + ((q11EdgeS003G006082F01LogK : Rat) * L2.lo)) = N3.frac (16726594655790385256532080757018165697928253940400447639548785822894871692617396754532820911458750801168962283133531044334027581746584547401203680370351981676787993969441743547) (6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9783884199816672522549661247532509483062555615130109890179556318534607779925254015250392620047585770271842780040142722876909808438869053277639362535766779494400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-119633700604264355074029777850514444937854616495569555296075299012211037186817721094933481302981168783450486506914759383592222911351458088 : Int) * 9783884199816672522549661247532509483062555615130109890179556318534607779925254015250392620047585770271842780040142722876909808438869053277639362535766779494400 + (140756162206681936926547546616996735669623856114797140441873329259286272745754910956771936071397567619613730166888150129637724539418317470601 : Int) * 2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745) * (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 : Int) = (-18225384850182904138331067228392207042124555612243882757080191606781563847014710483422578967917394150789901657207090229750514181928115428945350510477340133282647 : Int) * 2119347016815678029192994132023406297027524683444433674265300497833361227759977252698737401781392670256126316498530458675049972952267348745 * 9783884199816672522549661247532509483062555615130109890179556318534607779925254015250392620047585770271842780040142722876909808438869053277639362535766779494400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) / ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2))))) = N3.frac (-18225384850182904138331067228392207042124555612243882757080191606781563847014710483422578967917394150789901657207090229750514181928115428945350510477340133282647) (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1039165231575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18225384850182904138331067228392207042124555612243882757080191606781563847014710483422578967917394150789901657207090229750514181928115428945350510477340133282647 : Int) * 1039165231575 + (1 : Int) * 322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200) * (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 : Int) = (-18225384849872204579893571789187525892023719384753623795084190488429842632181838194791675172272124650846884060276217074405238156684152749478831544481533357183831 : Int) * 322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 * 1039165231575 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) / ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2))))) + ((q11EdgeS003G006082F01LogUp - q11EdgeS003G006082F01LogDown) / q11EdgeS003G006082F01LogDown)) = N3.frac (-18225384849872204579893571789187525892023719384753623795084190488429842632181838194791675172272124650846884060276217074405238156684152749478831544481533357183831) (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G006082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18225384849872204579893571789187525892023719384753623795084190488429842632181838194791675172272124650846884060276217074405238156684152749478831544481533357183831 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200) * (6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000 : Int) = (16726594655796311380513916596465597066951186557375971297690025617876361007450088203770460644273830054424863947933972670690451254674896456646549003557442787573377852899165887813 : Int) * 322868178593950193244138821168572812941064335299293626375925358511642056737533382503262956461570330418970811741324709854938023678482678758162098963680303723315200 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) / ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2))))) + ((q11EdgeS003G006082F01LogUp - q11EdgeS003G006082F01LogDown) / q11EdgeS003G006082F01LogDown)) + ((q11EdgeS003G006082F01LogK : Rat) * L2.hi)) = N3.frac (16726594655796311380513916596465597066951186557375971297690025617876361007450088203770460644273830054424863947933972670690451254674896456646549003557442787573377852899165887813) (6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2986427891637 : Int) * 6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000 ≤ (16726594655790385256532080757018165697928253940400447639548785822894871692617396754532820911458750801168962283133531044334027581746584547401203680370351981676787993969441743547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2399110484031806209802436678785140783514808358188895717831602482887469779085465728296581999609625334558976642656815559663377186987511861748079477807275116594563049365513961472 rfl
  have hInt115 : (16726594655790385256532080757018165697928253940400447639548785822894871692617396754532820911458750801168962283133531044334027581746584547401203680370351981676787993969441743547 : Int) * 1099511627776 < ((2986427891637 : Int)+1) * 6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3759111306166523586876846867063187100035155312528222094819561734329824088741632784415190088661903489655401938224774517831015659663235032290351670029034387405436950634486038527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) / ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2))))) + ((q11EdgeS003G006082F01LogK : Rat) * L2.lo))) = N3.frac (2986427891637) 1099511627776 := root129_rdn_cert (2986427891637 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2986427891639 : Int)-1) * 6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000 < (16726594655796311380513916596465597066951186557375971297690025617876361007450088203770460644273830054424863947933972670690451254674896456646549003557442787573377852899165887813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756730919504190900783810069385597263886392000344499400026270606113692361692104091346322457181083853666492860595402057477836230532785016376656511254140531869766101923830693887 rfl
  have hInt119 : (16726594655796311380513916596465597066951186557375971297690025617876361007450088203770460644273830054424863947933972670690451254674896456646549003557442787573377852899165887813 : Int) * 1099511627776 ≤ (2986427891639 : Int) * 6158221790198329796679283545848327883549963670717117812651164217217293867827098512711772088271528824214378580881590077494392846650746894038431147836309504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3401490870694138895895473476462730619663571670372618412624893611103601506134994421365449631090444970547885720286188020016556616117961877661774636582168972130233898076169306112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) / ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2))))) + ((q11EdgeS003G006082F01LogUp - q11EdgeS003G006082F01LogDown) / q11EdgeS003G006082F01LogDown)) + ((q11EdgeS003G006082F01LogK : Rat) * L2.hi))) = N3.frac (2986427891639) 1099511627776 := root129_rup_cert (2986427891639 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G006082F01LogPositive.lo = N3.frac (2986427891637) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G006082F01LogPositive.hi = N3.frac (2986427891639) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2986427891637 : Int) * 1099511627776 = (2986427891637 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) / ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2))))) + ((q11EdgeS003G006082F01LogK : Rat) * L2.lo))) = q11EdgeS003G006082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2986427891639 : Int) * 1099511627776 = (2986427891639 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G006082F01LogY * q11EdgeS003G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F01LogY) * q11EdgeS003G006082F01LogP6) / ((1 : Rat) - (q11EdgeS003G006082F01LogY ^ 2))))) + ((q11EdgeS003G006082F01LogUp - q11EdgeS003G006082F01LogDown) / q11EdgeS003G006082F01LogDown)) + ((q11EdgeS003G006082F01LogK : Rat) * L2.hi))) = q11EdgeS003G006082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G006082F01LogValue : QI := ⟨((2986427891637 : Rat) / 1099511627776), ((2986427891639 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082F01LogValue_exact : logI q11EdgeS003G006082F01LogArgument = q11EdgeS003G006082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082F01LogArgument q11EdgeS003G006082F01LogK q11EdgeS003G006082F01LogPositive q11EdgeS003G006082F01LogValue q11EdgeS003G006082F01LogK_exact q11EdgeS003G006082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F01LogArgument = N3.frac (385242577425051351447780844175539069281396041) (25475898858682115980209165386272176025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt7 : (0 : Int) * 25475898858682115980209165386272176025000000 < (385242577425051351447780844175539069281396041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385242577425051351447780844175539069281396040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082F01LogPositive.lo = N3.frac (2986427891637) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G006082F01LogPositive.hi = N3.frac (2986427891639) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G006082F01LogValue.lo = N3.frac (2986427891637) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G006082F01LogValue.hi = N3.frac (2986427891639) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2986427891637 : Int) * 1099511627776 = (2986427891637 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G006082F01LogPositive.lo = q11EdgeS003G006082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2986427891639 : Int) * 1099511627776 = (2986427891639 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G006082F01LogPositive.hi = q11EdgeS003G006082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082F01AtanMagnitude : Rat := ((19595934001118785414429 : Rat) / 1114427229050000000000)
def q11EdgeS003G006082F01AtanReduced : Rat := ((1114427229050000000000 : Rat) / 19595934001118785414429)
def q11EdgeS003G006082F01AtanRatio : Rat := ((1114427229050000000000 : Rat) / 19595934001118785414429)
def q11EdgeS003G006082F01AtanDown : Rat := ((62529588871 : Rat) / 1099511627776)
def q11EdgeS003G006082F01AtanUp : Rat := ((7816198609 : Rat) / 137438953472)
def q11EdgeS003G006082F01AtanIndex : Nat := 0
theorem q11EdgeS003G006082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082F01AtanArgument = q11EdgeS003G006082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082F01AtanArgument = N3.frac (19595934001118785414429) (1114427229050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (0 : Int) * 1114427229050000000000 ≤ (19595934001118785414429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19595934001118785414429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082F01AtanMagnitude = N3.frac (19595934001118785414429) (1114427229050000000000) := rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19595934001118785414429 : Int) * 1114427229050000000000 = (19595934001118785414429 : Int) * 1114427229050000000000 := rfl
  have hBridge11 : q11EdgeS003G006082F01AtanArgument = q11EdgeS003G006082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082F01AtanMagnitude = q11EdgeS003G006082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G006082F01AtanMagnitude = N3.frac (19595934001118785414429) (1114427229050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (1 : Int) * 1114427229050000000000 < (19595934001118785414429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18481506772068785414428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19595934001118785414429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19595934001118785414429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1114427229050000000000 * (19595934001118785414429 : Int) = (1114427229050000000000 : Int) * 1 * (19595934001118785414429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082F01AtanMagnitude) = N3.frac (1114427229050000000000) (19595934001118785414429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082F01AtanReduced = N3.frac (1114427229050000000000) (19595934001118785414429) := rfl
  have hInt14 : (19595934001118785414429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19595934001118785414429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114427229050000000000 : Int) * 19595934001118785414429 = (1114427229050000000000 : Int) * 19595934001118785414429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082F01AtanMagnitude) = q11EdgeS003G006082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082F01AtanIndex_exact : atIdx q11EdgeS003G006082F01AtanReduced = q11EdgeS003G006082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G006082F01AtanReduced = N3.frac (1114427229050000000000) (19595934001118785414429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19595934001118785414429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19595934001118785414428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1114427229050000000000 : Int) * 8 < (1 : Int) * 19595934001118785414429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10680516168718785414428 rfl
  have hBridge13 : q11EdgeS003G006082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G006082F01AtanIndex]
theorem q11EdgeS003G006082F01AtanRatio_exact : (q11EdgeS003G006082F01AtanReduced - (q11EdgeS003G006082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082F01AtanReduced * ((q11EdgeS003G006082F01AtanIndex : Rat) / 4)) = q11EdgeS003G006082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G006082F01AtanReduced = N3.frac (1114427229050000000000) (19595934001118785414429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G006082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G006082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G006082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19595934001118785414429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19595934001118785414429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1114427229050000000000 : Int) * 1 - (0 : Int) * 19595934001118785414429) * (19595934001118785414429 : Int) = (1114427229050000000000 : Int) * 19595934001118785414429 * 1 := rfl
  have hBridge16 : (q11EdgeS003G006082F01AtanReduced - ((q11EdgeS003G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114427229050000000000) (19595934001118785414429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19595934001118785414429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114427229050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19595934001118785414429 * 1 := rfl
  have hBridge22 : (q11EdgeS003G006082F01AtanReduced * ((q11EdgeS003G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082F01AtanReduced * ((q11EdgeS003G006082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19595934001118785414429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19595934001118785414429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1114427229050000000000 : Int) * 1 * (19595934001118785414429 : Int) = (1114427229050000000000 : Int) * 19595934001118785414429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082F01AtanReduced - ((q11EdgeS003G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082F01AtanReduced * ((q11EdgeS003G006082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1114427229050000000000) (19595934001118785414429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082F01AtanRatio = N3.frac (1114427229050000000000) (19595934001118785414429) := rfl
  have hInt35 : (19595934001118785414429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19595934001118785414429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1114427229050000000000 : Int) * 19595934001118785414429 = (1114427229050000000000 : Int) * 19595934001118785414429 := rfl
  have hBridge38 : ((q11EdgeS003G006082F01AtanReduced - ((q11EdgeS003G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082F01AtanReduced * ((q11EdgeS003G006082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082F01AtanDown_exact : rdn q11EdgeS003G006082F01AtanRatio = q11EdgeS003G006082F01AtanDown := by
  have hBridge1 : q11EdgeS003G006082F01AtanRatio = N3.frac (1114427229050000000000) (19595934001118785414429) := rfl
  have hInt2 : 0 < (19595934001118785414429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62529588871 : Int) * 19595934001118785414429 ≤ (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17454988093683278780341 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 < ((62529588871 : Int)+1) * 19595934001118785414429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2140945907435506634087 rfl
  have hBridge5 : (rdn q11EdgeS003G006082F01AtanRatio) = N3.frac (62529588871) 1099511627776 := root129_rdn_cert (62529588871 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62529588871 : Int) * 1099511627776 = (62529588871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082F01AtanRatio) = q11EdgeS003G006082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082F01AtanUp_exact : rup q11EdgeS003G006082F01AtanRatio = q11EdgeS003G006082F01AtanUp := by
  have hBridge1 : q11EdgeS003G006082F01AtanRatio = N3.frac (1114427229050000000000) (19595934001118785414429) := rfl
  have hInt2 : 0 < (19595934001118785414429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62529588872 : Int)-1) * 19595934001118785414429 < (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17454988093683278780340 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 ≤ (62529588872 : Int) * 19595934001118785414429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140945907435506634088 rfl
  have hBridge5 : (rup q11EdgeS003G006082F01AtanRatio) = N3.frac (62529588872) 1099511627776 := root129_rup_cert (62529588872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082F01AtanUp = N3.frac (7816198609) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62529588872 : Int) * 137438953472 = (7816198609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082F01AtanRatio) = q11EdgeS003G006082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082F01AtanH0 : Rat := ((8937868403456576640101245053462208800224492622536154238929865321035089914534937367026941914803748055616969138775635673189493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G006082F01AtanH1 : Rat := ((2462288618569552783653632444900849845487521165495685402641593412796264251468574423604037510194201467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G006082F01AtanH2 : Rat := ((1221603485718765346339531532920880644128551078994325766984754954749483174293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G006082F01AtanH3 : Rat := ((144325658627023564723078629333572684017129582467295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G006082F01AtanH4 : Rat := ((13262994470401534338276167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G006082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082F01AtanP1 : Rat := ((3909949484376287054641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G006082F01AtanP2 : Rat := ((15287704970374393006400507457978398919638881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G006082F01AtanP3 : Rat := ((59774154166212158697711629340087428551558646037959254982835096721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G006082F01AtanP4 : Rat := ((233713923261209920549504729474958481051208212470954965160562067621221763520947446932161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G006082F01AtanP5 : Rat := ((913809633746726849880770391755756258793026953127895078781903802046391811805557103944705417466775514027209201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G006082F01AtanP6 : Rat := ((3572949506286098368965390458483884290835339429459235019110866120719849044313599390206907966395710592279490651058839614577424951841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G006082F01AtanH6_exact : hsum (-q11EdgeS003G006082F01AtanDown ^ 2) 6 0 = q11EdgeS003G006082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge8 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (-3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082F01AtanH5_exact : hsum (-q11EdgeS003G006082F01AtanDown ^ 2) 5 1 = q11EdgeS003G006082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge8 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (-3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3909949484376287054641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH6)) = q11EdgeS003G006082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F01AtanDown ^ 2) 5 0 q11EdgeS003G006082F01AtanH6 q11EdgeS003G006082F01AtanH5 q11EdgeS003G006082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6fab3be33b74a895 : q11EdgeS003G006082F01AtanH4 = N3.frac (13262994470401534338276167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanH4_exact : hsum (-q11EdgeS003G006082F01AtanDown ^ 2) 4 2 = q11EdgeS003G006082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge8 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (-3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F01AtanH4 = N3.frac (13262994470401534338276167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fab3be33b74a895
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3909949484376287054641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3909949484376287054641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH5) = N3.frac (-3909949484376287054641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3909949484376287054641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13262994470401534338276167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH5)) = N3.frac (13262994470401534338276167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13262994470401534338276167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13262994470401534338276167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH5)) = q11EdgeS003G006082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F01AtanDown ^ 2) 4 1 q11EdgeS003G006082F01AtanH5 q11EdgeS003G006082F01AtanH4 q11EdgeS003G006082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b53a8e55193fd4d3 : q11EdgeS003G006082F01AtanH3 = N3.frac (144325658627023564723078629333572684017129582467295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanH3_exact : hsum (-q11EdgeS003G006082F01AtanDown ^ 2) 3 3 = q11EdgeS003G006082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge8 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (-3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F01AtanH3 = N3.frac (144325658627023564723078629333572684017129582467295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b53a8e55193fd4d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F01AtanH4 = N3.frac (13262994470401534338276167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fab3be33b74a895
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3909949484376287054641 : Int) * (13262994470401534338276167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-51857638390832025583738443619904989829677041047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH4) = N3.frac (-51857638390832025583738443619904989829677041047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-51857638390832025583738443619904989829677041047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144325658627023564723078629333572684017129582467295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH4)) = N3.frac (144325658627023564723078629333572684017129582467295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144325658627023564723078629333572684017129582467295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144325658627023564723078629333572684017129582467295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH4)) = q11EdgeS003G006082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F01AtanDown ^ 2) 3 2 q11EdgeS003G006082F01AtanH4 q11EdgeS003G006082F01AtanH3 q11EdgeS003G006082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6b182e81a86491cb : q11EdgeS003G006082F01AtanH2 = N3.frac (1221603485718765346339531532920880644128551078994325766984754954749483174293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanH2_exact : hsum (-q11EdgeS003G006082F01AtanDown ^ 2) 2 4 = q11EdgeS003G006082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge8 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (-3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F01AtanH2 = N3.frac (1221603485718765346339531532920880644128551078994325766984754954749483174293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b182e81a86491cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F01AtanH3 = N3.frac (144325658627023564723078629333572684017129582467295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b53a8e55193fd4d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3909949484376287054641 : Int) * (144325658627023564723078629333572684017129582467295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-564306034530998812338727018792377467979052308095634198703628549260466095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH3) = N3.frac (-564306034530998812338727018792377467979052308095634198703628549260466095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-564306034530998812338727018792377467979052308095634198703628549260466095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221603485718765346339531532920880644128551078994325766984754954749483174293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH3)) = N3.frac (1221603485718765346339531532920880644128551078994325766984754954749483174293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221603485718765346339531532920880644128551078994325766984754954749483174293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221603485718765346339531532920880644128551078994325766984754954749483174293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH3)) = q11EdgeS003G006082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F01AtanDown ^ 2) 2 3 q11EdgeS003G006082F01AtanH3 q11EdgeS003G006082F01AtanH2 q11EdgeS003G006082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_89511e1dd4f2daf5 : q11EdgeS003G006082F01AtanH1 = N3.frac (2462288618569552783653632444900849845487521165495685402641593412796264251468574423604037510194201467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanH1_exact : hsum (-q11EdgeS003G006082F01AtanDown ^ 2) 1 5 = q11EdgeS003G006082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge8 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (-3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F01AtanH1 = N3.frac (2462288618569552783653632444900849845487521165495685402641593412796264251468574423604037510194201467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_89511e1dd4f2daf5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F01AtanH2 = N3.frac (1221603485718765346339531532920880644128551078994325766984754954749483174293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b182e81a86491cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3909949484376287054641 : Int) * (1221603485718765346339531532920880644128551078994325766984754954749483174293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4776407919098361512617625724982846878602557826248546647239644238399531808065411672483700217543813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH2) = N3.frac (-4776407919098361512617625724982846878602557826248546647239644238399531808065411672483700217543813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4776407919098361512617625724982846878602557826248546647239644238399531808065411672483700217543813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462288618569552783653632444900849845487521165495685402641593412796264251468574423604037510194201467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH2)) = N3.frac (2462288618569552783653632444900849845487521165495685402641593412796264251468574423604037510194201467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462288618569552783653632444900849845487521165495685402641593412796264251468574423604037510194201467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462288618569552783653632444900849845487521165495685402641593412796264251468574423604037510194201467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH2)) = q11EdgeS003G006082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F01AtanDown ^ 2) 1 4 q11EdgeS003G006082F01AtanH2 q11EdgeS003G006082F01AtanH1 q11EdgeS003G006082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e473cb2122631bc : q11EdgeS003G006082F01AtanH0 = N3.frac (8937868403456576640101245053462208800224492622536154238929865321035089914534937367026941914803748055616969138775635673189493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanH0_exact : hsum (-q11EdgeS003G006082F01AtanDown ^ 2) 0 6 = q11EdgeS003G006082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge8 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (-3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F01AtanH0 = N3.frac (8937868403456576640101245053462208800224492622536154238929865321035089914534937367026941914803748055616969138775635673189493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e473cb2122631bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F01AtanH1 = N3.frac (2462288618569552783653632444900849845487521165495685402641593412796264251468574423604037510194201467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_89511e1dd4f2daf5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3909949484376287054641 : Int) * (2462288618569552783653632444900849845487521165495685402641593412796264251468574423604037510194201467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9627424114561623056514877528227344327937949617105233028369349378254095753417372364779234311929530308435352109934391358347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH1) = N3.frac (-9627424114561623056514877528227344327937949617105233028369349378254095753417372364779234311929530308435352109934391358347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9627424114561623056514877528227344327937949617105233028369349378254095753417372364779234311929530308435352109934391358347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937868403456576640101245053462208800224492622536154238929865321035089914534937367026941914803748055616969138775635673189493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH1)) = N3.frac (8937868403456576640101245053462208800224492622536154238929865321035089914534937367026941914803748055616969138775635673189493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937868403456576640101245053462208800224492622536154238929865321035089914534937367026941914803748055616969138775635673189493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937868403456576640101245053462208800224492622536154238929865321035089914534937367026941914803748055616969138775635673189493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082F01AtanDown ^ 2)) * q11EdgeS003G006082F01AtanH1)) = q11EdgeS003G006082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F01AtanDown ^ 2) 0 5 q11EdgeS003G006082F01AtanH1 q11EdgeS003G006082F01AtanH0 q11EdgeS003G006082F01AtanH1_exact hBridge33
theorem q11EdgeS003G006082F01AtanP0_exact : (q11EdgeS003G006082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G006082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0389374911261ab9 : q11EdgeS003G006082F01AtanP1 = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanP1_exact : (q11EdgeS003G006082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G006082F01AtanP1 = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0389374911261ab9
  have hBridge2 : q11EdgeS003G006082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge10 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3909949484376287054641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F01AtanP0 * (q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3909949484376287054641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3909949484376287054641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F01AtanP0 * (q11EdgeS003G006082F01AtanDown ^ 2)) = q11EdgeS003G006082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01AtanDown ^ 2) 0 q11EdgeS003G006082F01AtanP0 q11EdgeS003G006082F01AtanP1 q11EdgeS003G006082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d3fa17abc7d04380 : q11EdgeS003G006082F01AtanP2 = N3.frac (15287704970374393006400507457978398919638881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanP2_exact : (q11EdgeS003G006082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G006082F01AtanP2 = N3.frac (15287704970374393006400507457978398919638881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3fa17abc7d04380
  have hBridge2 : q11EdgeS003G006082F01AtanP1 = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0389374911261ab9
  have hBridge3 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge10 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3909949484376287054641 : Int) * (3909949484376287054641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15287704970374393006400507457978398919638881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F01AtanP1 * (q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (15287704970374393006400507457978398919638881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15287704970374393006400507457978398919638881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15287704970374393006400507457978398919638881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F01AtanP1 * (q11EdgeS003G006082F01AtanDown ^ 2)) = q11EdgeS003G006082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01AtanDown ^ 2) 1 q11EdgeS003G006082F01AtanP1 q11EdgeS003G006082F01AtanP2 q11EdgeS003G006082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fdf05bba02777e21 : q11EdgeS003G006082F01AtanP3 = N3.frac (59774154166212158697711629340087428551558646037959254982835096721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanP3_exact : (q11EdgeS003G006082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G006082F01AtanP3 = N3.frac (59774154166212158697711629340087428551558646037959254982835096721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fdf05bba02777e21
  have hBridge2 : q11EdgeS003G006082F01AtanP2 = N3.frac (15287704970374393006400507457978398919638881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3fa17abc7d04380
  have hBridge3 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge10 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15287704970374393006400507457978398919638881 : Int) * (3909949484376287054641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (59774154166212158697711629340087428551558646037959254982835096721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F01AtanP2 * (q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (59774154166212158697711629340087428551558646037959254982835096721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59774154166212158697711629340087428551558646037959254982835096721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (59774154166212158697711629340087428551558646037959254982835096721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F01AtanP2 * (q11EdgeS003G006082F01AtanDown ^ 2)) = q11EdgeS003G006082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01AtanDown ^ 2) 2 q11EdgeS003G006082F01AtanP2 q11EdgeS003G006082F01AtanP3 q11EdgeS003G006082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0d54f29cacec6bed : q11EdgeS003G006082F01AtanP4 = N3.frac (233713923261209920549504729474958481051208212470954965160562067621221763520947446932161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanP4_exact : (q11EdgeS003G006082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G006082F01AtanP4 = N3.frac (233713923261209920549504729474958481051208212470954965160562067621221763520947446932161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d54f29cacec6bed
  have hBridge2 : q11EdgeS003G006082F01AtanP3 = N3.frac (59774154166212158697711629340087428551558646037959254982835096721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fdf05bba02777e21
  have hBridge3 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge10 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59774154166212158697711629340087428551558646037959254982835096721 : Int) * (3909949484376287054641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (233713923261209920549504729474958481051208212470954965160562067621221763520947446932161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F01AtanP3 * (q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (233713923261209920549504729474958481051208212470954965160562067621221763520947446932161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233713923261209920549504729474958481051208212470954965160562067621221763520947446932161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (233713923261209920549504729474958481051208212470954965160562067621221763520947446932161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F01AtanP3 * (q11EdgeS003G006082F01AtanDown ^ 2)) = q11EdgeS003G006082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01AtanDown ^ 2) 3 q11EdgeS003G006082F01AtanP3 q11EdgeS003G006082F01AtanP4 q11EdgeS003G006082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c53044a9040c7d03 : q11EdgeS003G006082F01AtanP5 = N3.frac (913809633746726849880770391755756258793026953127895078781903802046391811805557103944705417466775514027209201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanP5_exact : (q11EdgeS003G006082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G006082F01AtanP5 = N3.frac (913809633746726849880770391755756258793026953127895078781903802046391811805557103944705417466775514027209201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c53044a9040c7d03
  have hBridge2 : q11EdgeS003G006082F01AtanP4 = N3.frac (233713923261209920549504729474958481051208212470954965160562067621221763520947446932161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d54f29cacec6bed
  have hBridge3 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge10 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233713923261209920549504729474958481051208212470954965160562067621221763520947446932161 : Int) * (3909949484376287054641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (913809633746726849880770391755756258793026953127895078781903802046391811805557103944705417466775514027209201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F01AtanP4 * (q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (913809633746726849880770391755756258793026953127895078781903802046391811805557103944705417466775514027209201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (913809633746726849880770391755756258793026953127895078781903802046391811805557103944705417466775514027209201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (913809633746726849880770391755756258793026953127895078781903802046391811805557103944705417466775514027209201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F01AtanP4 * (q11EdgeS003G006082F01AtanDown ^ 2)) = q11EdgeS003G006082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01AtanDown ^ 2) 4 q11EdgeS003G006082F01AtanP4 q11EdgeS003G006082F01AtanP5 q11EdgeS003G006082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_995f1ece52504cc6 : q11EdgeS003G006082F01AtanP6 = N3.frac (3572949506286098368965390458483884290835339429459235019110866120719849044313599390206907966395710592279490651058839614577424951841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanP6_exact : (q11EdgeS003G006082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G006082F01AtanP6 = N3.frac (3572949506286098368965390458483884290835339429459235019110866120719849044313599390206907966395710592279490651058839614577424951841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_995f1ece52504cc6
  have hBridge2 : q11EdgeS003G006082F01AtanP5 = N3.frac (913809633746726849880770391755756258793026953127895078781903802046391811805557103944705417466775514027209201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c53044a9040c7d03
  have hBridge3 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62529588871 : Int) * (62529588871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3909949484376287054641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F01AtanDown ^ 2) = (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanDown) := pow_two q11EdgeS003G006082F01AtanDown
  have hBridge10 : (q11EdgeS003G006082F01AtanDown ^ 2) = N3.frac (3909949484376287054641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (913809633746726849880770391755756258793026953127895078781903802046391811805557103944705417466775514027209201 : Int) * (3909949484376287054641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3572949506286098368965390458483884290835339429459235019110866120719849044313599390206907966395710592279490651058839614577424951841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F01AtanP5 * (q11EdgeS003G006082F01AtanDown ^ 2)) = N3.frac (3572949506286098368965390458483884290835339429459235019110866120719849044313599390206907966395710592279490651058839614577424951841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3572949506286098368965390458483884290835339429459235019110866120719849044313599390206907966395710592279490651058839614577424951841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3572949506286098368965390458483884290835339429459235019110866120719849044313599390206907966395710592279490651058839614577424951841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F01AtanP5 * (q11EdgeS003G006082F01AtanDown ^ 2)) = q11EdgeS003G006082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F01AtanDown ^ 2) 5 q11EdgeS003G006082F01AtanP5 q11EdgeS003G006082F01AtanP6 q11EdgeS003G006082F01AtanP5_exact hBridge19
def q11EdgeS003G006082F01AtanSeries : QI := ⟨((8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449 : Rat) / (45045 * 2 ^ 520)), ((8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G006082F01AtanShifted : QI := ⟨((8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449 : Rat) / (45045 * 2 ^ 520)), ((8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G006082F01AtanPositive : QI := ⟨((4464744584662731443476083315594994511564590615179572787534825074983829184719841148682552966072897084596547592316514613954126130280852247795808412252131404266670025480853030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4464744584665413570713182719605868665736463370021844712212586723986896637873412931992545535484599916989308059273302848566026316717631589800235935892858305183732660764531718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G006082F01AtanValue : QI := ⟨((1664646518575 : Rat) / 1099511627776), ((1664646518577 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b3307af74483c25e : q11EdgeS003G006082F01AtanSeries.lo = N3.frac (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a7951a56e234f42 : q11EdgeS003G006082F01AtanSeries.hi = N3.frac (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanSeries_exact : atser q11EdgeS003G006082F01AtanRatio = q11EdgeS003G006082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082F01AtanRatio q11EdgeS003G006082F01AtanDown q11EdgeS003G006082F01AtanUp q11EdgeS003G006082F01AtanH0 q11EdgeS003G006082F01AtanP6 q11EdgeS003G006082F01AtanSeries
    q11EdgeS003G006082F01AtanDown_exact q11EdgeS003G006082F01AtanUp_exact q11EdgeS003G006082F01AtanH0_exact q11EdgeS003G006082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F01AtanDown = N3.frac (62529588871) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082F01AtanUp = N3.frac (7816198609) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G006082F01AtanH0 = N3.frac (8937868403456576640101245053462208800224492622536154238929865321035089914534937367026941914803748055616969138775635673189493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e473cb2122631bc
  have hBridge7 : q11EdgeS003G006082F01AtanP6 = N3.frac (3572949506286098368965390458483884290835339429459235019110866120719849044313599390206907966395710592279490651058839614577424951841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_995f1ece52504cc6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (62529588871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62529588871 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G006082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (62529588871 : Int) * (8937868403456576640101245053462208800224492622536154238929865321035089914534937367026941914803748055616969138775635673189493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (558881236651240892606633385008214331413595696191758313893728381527724600520388160725929909513075874567594722498735442956220314566932403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanH0) = N3.frac (558881236651240892606633385008214331413595696191758313893728381527724600520388160725929909513075874567594722498735442956220314566932403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62529588871 : Int) * (3572949506286098368965390458483884290835339429459235019110866120719849044313599390206907966395710592279490651058839614577424951841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (223415063684912161114069530996983478685069167681821671599168286497334815310111630263834258762858467033136457135997361929854480636474704561511 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanP6) = N3.frac (223415063684912161114069530996983478685069167681821671599168286497334815310111630263834258762858467033136457135997361929854480636474704561511) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (223415063684912161114069530996983478685069167681821671599168286497334815310111630263834258762858467033136457135997361929854480636474704561511 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (223415063684912161114069530996983478685069167681821671599168286497334815310111630263834258762858467033136457135997361929854480636474704561511 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanP6) / (13 : Rat)) = N3.frac (223415063684912161114069530996983478685069167681821671599168286497334815310111630263834258762858467033136457135997361929854480636474704561511) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((558881236651240892606633385008214331413595696191758313893728381527724600520388160725929909513075874567594722498735442956220314566932403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (223415063684912161114069530996983478685069167681821671599168286497334815310111630263834258762858467033136457135997361929854480636474704561511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanH0) - ((q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanP6) / (13 : Rat))) = N3.frac (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((558881236651240892606633385008214331413595696191758313893728381527724600520388160725929909513075874567594722498735442956220314566932403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (223415063684912161114069530996983478685069167681821671599168286497334815310111630263834258762858467033136457135997361929854480636474704561511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8783397442115906821265494712596448228598727801645606857195211892928027765577844714834246612152544937416966991090272267052553277701968633434638822966312627707679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanH0) + ((q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanP6) / (13 : Rat))) = N3.frac (8783397442115906821265494712596448228598727801645606857195211892928027765577844714834246612152544937416966991090272267052553277701968633434638822966312627707679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7816198609 : Int) * 1099511627776 - (62529588871 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G006082F01AtanUp - q11EdgeS003G006082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8783397442115906821265494712596448228598727801645606857195211892928027765577844714834246612152544937416966991090272267052553277701968633434638822966312627707679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanH0) + ((q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G006082F01AtanUp - q11EdgeS003G006082F01AtanDown)) = N3.frac (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G006082F01AtanSeries.lo = N3.frac (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3307af74483c25e
  have hBridge52 : q11EdgeS003G006082F01AtanSeries.hi = N3.frac (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a7951a56e234f42
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanH0) - ((q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanP6) / (13 : Rat))) = q11EdgeS003G006082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanH0) + ((q11EdgeS003G006082F01AtanDown * q11EdgeS003G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G006082F01AtanUp - q11EdgeS003G006082F01AtanDown)) = q11EdgeS003G006082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_079ffce4ed47a637 : q11EdgeS003G006082F01AtanShifted.lo = N3.frac (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bee29c26f9dcb916 : q11EdgeS003G006082F01AtanShifted.hi = N3.frac (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanShifted_exact : atanS q11EdgeS003G006082F01AtanReduced = q11EdgeS003G006082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082F01AtanReduced q11EdgeS003G006082F01AtanRatio q11EdgeS003G006082F01AtanIndex q11EdgeS003G006082F01AtanSeries q11EdgeS003G006082F01AtanShifted
    q11EdgeS003G006082F01AtanIndex_exact q11EdgeS003G006082F01AtanRatio_exact q11EdgeS003G006082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F01AtanSeries.lo = N3.frac (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3307af74483c25e
  have hBridge5 : q11EdgeS003G006082F01AtanSeries.hi = N3.frac (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a7951a56e234f42
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G006082F01AtanSeries.lo) = N3.frac (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G006082F01AtanSeries.hi) = N3.frac (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G006082F01AtanShifted.lo = N3.frac (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_079ffce4ed47a637
  have hBridge17 : q11EdgeS003G006082F01AtanShifted.hi = N3.frac (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bee29c26f9dcb916
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G006082F01AtanSeries.lo) = q11EdgeS003G006082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G006082F01AtanSeries.hi) = q11EdgeS003G006082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G006082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6d32c5ec73230beb : q11EdgeS003G006082F01AtanPositive.lo = N3.frac (4464744584662731443476083315594994511564590615179572787534825074983829184719841148682552966072897084596547592316514613954126130280852247795808412252131404266670025480853030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aae1dc4f53d954ea : q11EdgeS003G006082F01AtanPositive.hi = N3.frac (4464744584665413570713182719605868665736463370021844712212586723986896637873412931992545535484599916989308059273302848566026316717631589800235935892858305183732660764531718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F01AtanPositive_exact : atanP q11EdgeS003G006082F01AtanMagnitude = q11EdgeS003G006082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082F01AtanMagnitude q11EdgeS003G006082F01AtanReduced q11EdgeS003G006082F01AtanShifted q11EdgeS003G006082F01AtanPositive
    q11EdgeS003G006082F01AtanReduced_exact q11EdgeS003G006082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F01AtanMagnitude = N3.frac (19595934001118785414429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (1 : Int) * 1114427229050000000000 < (19595934001118785414429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18481506772068785414428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082F01AtanShifted.lo = N3.frac (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_079ffce4ed47a637
  have hBridge24 : q11EdgeS003G006082F01AtanShifted.hi = N3.frac (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bee29c26f9dcb916
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8783397442256525984714478582659032275814760977888052460531555518418478490824169584809382954510864125829461986931166671164917039030294087499112363777934468685599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4464744584662731443476083315594994511564590615179572787534825074983829184719841148682552966072897084596547592316514613954126130280852247795808412252131404266670025480853030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082F01AtanShifted.hi) = N3.frac (4464744584662731443476083315594994511564590615179572787534825074983829184719841148682552966072897084596547592316514613954126130280852247795808412252131404266670025480853030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8783397442115905272999103376155171708096877992550099569665879857903843583341619288303976513078947209045553764481095727416905325240250459543088012196610016436449 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4464744584665413570713182719605868665736463370021844712212586723986896637873412931992545535484599916989308059273302848566026316717631589800235935892858305183732660764531718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082F01AtanShifted.lo) = N3.frac (4464744584665413570713182719605868665736463370021844712212586723986896637873412931992545535484599916989308059273302848566026316717631589800235935892858305183732660764531718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082F01AtanPositive.lo = N3.frac (4464744584662731443476083315594994511564590615179572787534825074983829184719841148682552966072897084596547592316514613954126130280852247795808412252131404266670025480853030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d32c5ec73230beb
  have hBridge46 : q11EdgeS003G006082F01AtanPositive.hi = N3.frac (4464744584665413570713182719605868665736463370021844712212586723986896637873412931992545535484599916989308059273302848566026316717631589800235935892858305183732660764531718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aae1dc4f53d954ea
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4464744584662731443476083315594994511564590615179572787534825074983829184719841148682552966072897084596547592316514613954126130280852247795808412252131404266670025480853030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4464744584662731443476083315594994511564590615179572787534825074983829184719841148682552966072897084596547592316514613954126130280852247795808412252131404266670025480853030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082F01AtanShifted.hi) = q11EdgeS003G006082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4464744584665413570713182719605868665736463370021844712212586723986896637873412931992545535484599916989308059273302848566026316717631589800235935892858305183732660764531718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4464744584665413570713182719605868665736463370021844712212586723986896637873412931992545535484599916989308059273302848566026316717631589800235935892858305183732660764531718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082F01AtanShifted.lo) = q11EdgeS003G006082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082F01AtanValue_exact : atanI q11EdgeS003G006082F01AtanArgument = q11EdgeS003G006082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082F01AtanArgument q11EdgeS003G006082F01AtanMagnitude q11EdgeS003G006082F01AtanPositive q11EdgeS003G006082F01AtanValue
    q11EdgeS003G006082F01AtanMagnitude_exact q11EdgeS003G006082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F01AtanArgument = N3.frac (19595934001118785414429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (0 : Int) * 1114427229050000000000 ≤ (19595934001118785414429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19595934001118785414429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082F01AtanPositive.lo = N3.frac (4464744584662731443476083315594994511564590615179572787534825074983829184719841148682552966072897084596547592316514613954126130280852247795808412252131404266670025480853030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d32c5ec73230beb
  have hBridge10 : q11EdgeS003G006082F01AtanPositive.hi = N3.frac (4464744584665413570713182719605868665736463370021844712212586723986896637873412931992545535484599916989308059273302848566026316717631589800235935892858305183732660764531718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aae1dc4f53d954ea
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1664646518575 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4464744584662731443476083315594994511564590615179572787534825074983829184719841148682552966072897084596547592316514613954126130280852247795808412252131404266670025480853030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1793597273972153938897545340778126140337602073112822728540908521559917819330366394354752558024621832506346997314295772726595985707422994037379393700798019520112748749737951232 rfl
  have hInt13 : (4464744584662731443476083315594994511564590615179572787534825074983829184719841148682552966072897084596547592316514613954126130280852247795808412252131404266670025480853030557 : Int) * 1099511627776 < ((1664646518575 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1155400324681480271797337257093857935894370746167374340304588671957889117850604912139585468151785222670886816416223095245607840714765156564364276804470818879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G006082F01AtanPositive.lo) = N3.frac (1664646518575) 1099511627776 := root129_rdn_cert (1664646518575 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1664646518577 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4464744584665413570713182719605868665736463370021844712212586723986896637873412931992545535484599916989308059273302848566026316717631589800235935892858305183732660764531718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1793629759684030928918367201109136015077419290302800623204074362052446857782474288186462480001976759049206074639534514295523801503551960667992358386934474425878453218101428223 rfl
  have hInt17 : (4464744584665413570713182719605868665736463370021844712212586723986896637873412931992545535484599916989308059273302848566026316717631589800235935892858305183732660764531718499 : Int) * 1099511627776 ≤ (1664646518577 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1155367838969603281776515396762848061154553528977396445641422831465360079398497018307875546174430296128027739090984353676680024918636189933751312118334363974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G006082F01AtanPositive.hi) = N3.frac (1664646518577) 1099511627776 := root129_rup_cert (1664646518577 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082F01AtanValue.lo = N3.frac (1664646518575) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G006082F01AtanValue.hi = N3.frac (1664646518577) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664646518575 : Int) * 1099511627776 = (1664646518575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082F01AtanPositive.lo) = q11EdgeS003G006082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664646518577 : Int) * 1099511627776 = (1664646518577 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082F01AtanPositive.hi) = q11EdgeS003G006082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082F01 : EV := ⟨⟨((1896056859435 : Rat) / 1099511627776), ((1896056859441 : Rat) / 1099511627776)⟩, ⟨((2986427891637 : Rat) / 2199023255552), ((2986427891639 : Rat) / 2199023255552)⟩, ⟨((1664646518575 : Rat) / 1099511627776), ((1664646518577 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G006082F01AtU_exact : edge q11EdgeS003G006082F01U q11EdgeS003G006082Y = q11EdgeS003G006082F01 := by
  refine q11Edge082_exact q11EdgeS003G006082F01U q11EdgeS003G006082Y q11EdgeS003G006082F01LogArgument q11EdgeS003G006082F01AtanArgument q11EdgeS003G006082F01LogValue q11EdgeS003G006082F01AtanValue q11EdgeS003G006082F01
    q11EdgeS003G006082F01LogArgument_exact q11EdgeS003G006082F01AtanArgument_exact q11EdgeS003G006082F01LogValue_exact q11EdgeS003G006082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F01U = N3.frac (19595934001118785414429) (5047365536463761605000) := rfl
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
  have hInt18 : (0 : Int) * 5047365536463761605000 ≤ (19595934001118785414429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19595934001118785414429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082F01LogValue.lo = N3.frac (2986427891637) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G006082F01LogValue.hi = N3.frac (2986427891639) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2986427891637 : Int) * (2199023255552 : Int) = (2986427891637 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.lo) = N3.frac (2986427891637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2986427891639 : Int) * (2199023255552 : Int) = (2986427891639 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.hi) = N3.frac (2986427891639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082F01AtanValue.lo = N3.frac (1664646518575) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G006082F01AtanValue.hi = N3.frac (1664646518577) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2986427891637 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (787404636085 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.lo) - (1 : Rat)) = N3.frac (787404636085) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2219854838791101602059824136192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19595934001118785414429 : Int) * (787404636085 : Int) * (2219854838791101602059824136192000 : Int) = (3085985856179323042421134530614093 : Int) * 5047365536463761605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.lo) - (1 : Rat))) = N3.frac (3085985856179323042421134530614093) (2219854838791101602059824136192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (1664646518575 : Int) * (8671307964027740633046188032 : Int) = (2898636573505104069693359375 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082F01AtanValue.lo) = N3.frac (2898636573505104069693359375) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2219854838791101602059824136192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2219854838791101602059824136192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3085985856179323042421134530614093 : Int) * 8671307964027740633046188032 + (2898636573505104069693359375 : Int) * 2219854838791101602059824136192000) * (2219854838791101602059824136192000 : Int) = (3828036818996629684262634530614093 : Int) * 2219854838791101602059824136192000 * 8671307964027740633046188032 := rfl
  have hBridge57 : ((q11EdgeS003G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F01AtanValue.lo)) = N3.frac (3828036818996629684262634530614093) (2219854838791101602059824136192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2986427891639 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (787404636087 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.hi) - (1 : Rat)) = N3.frac (787404636087) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19595934001118785414429 : Int) * (787404636087 : Int) * (11099274193955508010299120680960000 : Int) = (15429929280935807080107910223899323 : Int) * 5047365536463761605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.hi) - (1 : Rat))) = N3.frac (15429929280935807080107910223899323) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (1664646518577 : Int) * (8671307964027740633046188032 : Int) = (2898636573508586654784140625 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082F01AtanValue.hi) = N3.frac (2898636573508586654784140625) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15429929280935807080107910223899323 : Int) * 8671307964027740633046188032 + (2898636573508586654784140625 : Int) * 11099274193955508010299120680960000) * (11099274193955508010299120680960000 : Int) = (19140184095026797998231610223899323 : Int) * 11099274193955508010299120680960000 * 8671307964027740633046188032 := rfl
  have hBridge77 : ((q11EdgeS003G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F01AtanValue.hi)) = N3.frac (19140184095026797998231610223899323) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2219854838791101602059824136192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1896056859435 : Int) * 2219854838791101602059824136192000 ≤ (3828036818996629684262634530614093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1601067575942944393071859144327168 rfl
  have hInt80 : (3828036818996629684262634530614093 : Int) * 1099511627776 < ((1896056859435 : Int)+1) * 2219854838791101602059824136192000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618787262848157208987964991864831 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F01AtanValue.lo))) = N3.frac (1896056859435) 1099511627776 := root129_rdn_cert (1896056859435 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11099274193955508010299120680960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1896056859441 : Int)-1) * 11099274193955508010299120680960000 < (19140184095026797998231610223899323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502184279262193402536645411995647 rfl
  have hInt84 : (19140184095026797998231610223899323 : Int) * 1099511627776 ≤ (1896056859441 : Int) * 11099274193955508010299120680960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10597089914693314607762475268964352 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F01AtanValue.hi))) = N3.frac (1896056859441) 1099511627776 := root129_rup_cert (1896056859441 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082F01.g.lo = N3.frac (1896056859435) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1896056859435 : Int) * 1099511627776 = (1896056859435 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F01AtanValue.lo))) = q11EdgeS003G006082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082F01.g.hi = N3.frac (1896056859441) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1896056859441 : Int) * 1099511627776 = (1896056859441 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F01AtanValue.hi))) = q11EdgeS003G006082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082F01.l.lo = N3.frac (2986427891637) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2986427891637 : Int) * 2199023255552 = (2986427891637 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.lo) = q11EdgeS003G006082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082F01.l.hi = N3.frac (2986427891639) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2986427891639 : Int) * 2199023255552 = (2986427891639 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F01LogValue.hi) = q11EdgeS003G006082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082F01.a.lo = N3.frac (1664646518575) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1664646518575 : Int) * 1099511627776 = (1664646518575 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G006082F01AtanValue.lo = q11EdgeS003G006082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082F01.a.hi = N3.frac (1664646518577) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1664646518577 : Int) * 1099511627776 = (1664646518577 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G006082F01AtanValue.hi = q11EdgeS003G006082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082F01_exact : edge (q11EdgeS003G006082X + frequencyEdge 1) q11EdgeS003G006082Y = q11EdgeS003G006082F01 := by
  rw [q11EdgeS003G006082F01U_exact]
  exact q11EdgeS003G006082F01AtU_exact

end Li2Lean.P0.Q11Data
end
