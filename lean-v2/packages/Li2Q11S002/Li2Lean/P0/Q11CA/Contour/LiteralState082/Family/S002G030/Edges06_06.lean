/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G030.Coordinates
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
def q11EdgeS002G030082P06U : Rat := ((436905755134910742081 : Rat) / 314755472843930845000)
def q11EdgeS002G030082P06LogArgument : Rat := ((194582865476524629353876310638846104210561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082P06AtanArgument : Rat := ((436905755134910742081 : Rat) / 60796600287500000000)
theorem q11EdgeS002G030082P06U_exact : q11EdgeS002G030082X - pinnedEdge 6 = q11EdgeS002G030082P06U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 32 - (32 : Int) * 314755472843930845000) * (314755472843930845000 : Int) = (436905755134910742081 : Int) * 314755472843930845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G030082X - pinnedEdge 6) = N3.frac (436905755134910742081) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082P06U = N3.frac (436905755134910742081) (314755472843930845000) := rfl
  have hInt9 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (436905755134910742081 : Int) * 314755472843930845000 = (436905755134910742081 : Int) * 314755472843930845000 := rfl
  have hBridge12 : (q11EdgeS002G030082X - pinnedEdge 6) = q11EdgeS002G030082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082P06LogArgument_exact : q11EdgeS002G030082P06U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082P06LogArgument := by
  have hBridge1 : q11EdgeS002G030082P06U = N3.frac (436905755134910742081) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (436905755134910742081 : Int) * (436905755134910742081 : Int) * (99071007685206487618886951142414025000000 : Int) = (190886638870006584271220060638846104210561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082P06U * q11EdgeS002G030082P06U) = N3.frac (190886638870006584271220060638846104210561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06U ^ 2) = (q11EdgeS002G030082P06U * q11EdgeS002G030082P06U) := pow_two q11EdgeS002G030082P06U
  have hBridge8 : (q11EdgeS002G030082P06U ^ 2) = N3.frac (190886638870006584271220060638846104210561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((190886638870006584271220060638846104210561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (194582865476524629353876310638846104210561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082P06U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (194582865476524629353876310638846104210561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082P06LogArgument = N3.frac (194582865476524629353876310638846104210561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194582865476524629353876310638846104210561 : Int) * 99071007685206487618886951142414025000000 = (194582865476524629353876310638846104210561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082P06U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082P06AtanArgument_exact : q11EdgeS002G030082P06U / q11EdgeS002G030082Y = q11EdgeS002G030082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G030082P06U = N3.frac (436905755134910742081) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (436905755134910742081 : Int) * 62951094568786169 * (60796600287500000000 : Int) = (436905755134910742081 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082P06U / q11EdgeS002G030082Y) = N3.frac (436905755134910742081) (60796600287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082P06AtanArgument = N3.frac (436905755134910742081) (60796600287500000000) := rfl
  have hInt10 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (436905755134910742081 : Int) * 60796600287500000000 = (436905755134910742081 : Int) * 60796600287500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082P06U / q11EdgeS002G030082Y) = q11EdgeS002G030082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082P06LogK : Int := 1
def q11EdgeS002G030082P06LogDown : Rat := ((269940379325 : Rat) / 274877906944)
def q11EdgeS002G030082P06LogUp : Rat := ((1079761517301 : Rat) / 1099511627776)
def q11EdgeS002G030082P06LogY : Rat := ((-4937527619 : Rat) / 544818286269)
theorem q11EdgeS002G030082P06LogK_exact : logRed q11EdgeS002G030082P06LogArgument = q11EdgeS002G030082P06LogK := by
  have hBridge1 : q11EdgeS002G030082P06LogArgument = N3.frac (194582865476524629353876310638846104210561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (20161862361902144400706459578349896047041 : Int) * 194582865476524629353876310638846104210561 + (-39599404945873225266224321973599318738313 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082P06LogArgument.num = (194582865476524629353876310638846104210561 : Int) ∧ q11EdgeS002G030082P06LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (20161862361902144400706459578349896047041) (-39599404945873225266224321973599318738313) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 194582865476524629353876310638846104210561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (194582865476524629353876310638846104210561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 194582865476524629353876310638846104210561 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99071007685206487618886951142414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99071007685206487618886951142414025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99071007685206487618886951142414025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198142015370412975237773902284828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194582865476524629353876310638846104210561 : Int) * 1 * (198142015370412975237773902284828050000000 : Int) = (194582865476524629353876310638846104210561 : Int) * 99071007685206487618886951142414025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082P06LogArgument / pow2z (1 : Int)) = N3.frac (194582865476524629353876310638846104210561) (198142015370412975237773902284828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (198142015370412975237773902284828050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198142015370412975237773902284828049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (194582865476524629353876310638846104210561 : Int) * 3 ≤ (4 : Int) * 198142015370412975237773902284828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208819465052078012889466677222773887368317 rfl
  have hBridge42 : (q11EdgeS002G030082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (198142015370412975237773902284828050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198142015370412975237773902284828049999999 rfl
  have hInt45 : (2 : Int) * 198142015370412975237773902284828050000000 ≤ (194582865476524629353876310638846104210561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187464565688747937586081127346882212631683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G030082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G030082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 194582865476524629353876310638846104210561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G030082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G030082P06LogDown_exact : rdn (q11EdgeS002G030082P06LogArgument / pow2z q11EdgeS002G030082P06LogK) = q11EdgeS002G030082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P06LogArgument = N3.frac (194582865476524629353876310638846104210561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198142015370412975237773902284828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194582865476524629353876310638846104210561 : Int) * 1 * (198142015370412975237773902284828050000000 : Int) = (194582865476524629353876310638846104210561 : Int) * 99071007685206487618886951142414025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P06LogArgument / pow2z q11EdgeS002G030082P06LogK) = N3.frac (194582865476524629353876310638846104210561) (198142015370412975237773902284828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (198142015370412975237773902284828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1079761517300 : Int) * 198142015370412975237773902284828050000000 ≤ (194582865476524629353876310638846104210561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174993465889536440475234461309787560142336 rfl
  have hInt18 : (194582865476524629353876310638846104210561 : Int) * 1099511627776 < ((1079761517300 : Int)+1) * 198142015370412975237773902284828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23148549480876534762539440975040489857663 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082P06LogArgument / pow2z q11EdgeS002G030082P06LogK)) = N3.frac (1079761517300) 1099511627776 := root129_rdn_cert (1079761517300 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P06LogDown = N3.frac (269940379325) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079761517300 : Int) * 274877906944 = (269940379325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082P06LogArgument / pow2z q11EdgeS002G030082P06LogK)) = q11EdgeS002G030082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P06LogUp_exact : rup (q11EdgeS002G030082P06LogArgument / pow2z q11EdgeS002G030082P06LogK) = q11EdgeS002G030082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P06LogArgument = N3.frac (194582865476524629353876310638846104210561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198142015370412975237773902284828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194582865476524629353876310638846104210561 : Int) * 1 * (198142015370412975237773902284828050000000 : Int) = (194582865476524629353876310638846104210561 : Int) * 99071007685206487618886951142414025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P06LogArgument / pow2z q11EdgeS002G030082P06LogK) = N3.frac (194582865476524629353876310638846104210561) (198142015370412975237773902284828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (198142015370412975237773902284828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1079761517301 : Int)-1) * 198142015370412975237773902284828050000000 < (194582865476524629353876310638846104210561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174993465889536440475234461309787560142335 rfl
  have hInt18 : (194582865476524629353876310638846104210561 : Int) * 1099511627776 ≤ (1079761517301 : Int) * 198142015370412975237773902284828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23148549480876534762539440975040489857664 rfl
  have hBridge19 : (rup (q11EdgeS002G030082P06LogArgument / pow2z q11EdgeS002G030082P06LogK)) = N3.frac (1079761517301) 1099511627776 := root129_rup_cert (1079761517301 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P06LogUp = N3.frac (1079761517301) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079761517301 : Int) * 1099511627776 = (1079761517301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082P06LogArgument / pow2z q11EdgeS002G030082P06LogK)) = q11EdgeS002G030082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P06LogY_exact : logCoordinate q11EdgeS002G030082P06LogDown = q11EdgeS002G030082P06LogY := by
  have hBridge1 : q11EdgeS002G030082P06LogDown = N3.frac (269940379325) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((269940379325 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-4937527619 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082P06LogDown - (1 : Rat)) = N3.frac (-4937527619) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((269940379325 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (544818286269 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082P06LogDown + (1 : Rat)) = N3.frac (544818286269) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4937527619 : Int) * 274877906944 * (544818286269 : Int) = (-4937527619 : Int) * 274877906944 * (544818286269 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082P06LogDown - (1 : Rat)) / (q11EdgeS002G030082P06LogDown + (1 : Rat))) = N3.frac (-4937527619) (544818286269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082P06LogDown = ((q11EdgeS002G030082P06LogDown - (1 : Rat)) / (q11EdgeS002G030082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082P06LogDown = N3.frac (-4937527619) (544818286269) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt23 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4937527619 : Int) * 544818286269 = (-4937527619 : Int) * 544818286269 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082P06LogDown = q11EdgeS002G030082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082P06LogH0 : Rat := ((887134313874162058312550862667041231244486461561687761140319765026388735146968787544116834156566466919306300895522802412 : Rat) / 887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385)
def q11EdgeS002G030082P06LogH1 : Rat := ((996263647630194783280468671813935814217344725559622099320701041035022443857942537341258157740907 : Rat) / 2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785)
def q11EdgeS002G030082P06LogH2 : Rat := ((2013846011650250074563498127016565972750377766270745824549559811266954592 : Rat) / 10068639332073218916836347392978555372387991324809316668202136280537364185)
def q11EdgeS002G030082P06LogH3 : Rat := ((969230634571948888901641263024465344073208850791 : Rat) / 6784181033062381586741737862883938585464070394717)
def q11EdgeS002G030082P06LogH4 : Rat := ((362812892021653984847380 : Rat) / 3265096615583990373343971)
def q11EdgeS002G030082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P06LogP1 : Rat := ((24379178988387809161 : Rat) / 296826965053090033940361)
def q11EdgeS002G030082P06LogP2 : Rat := ((594344368147849642042560614081355523921 : Rat) / 88106247182628332295347244972518682928104810321)
def q11EdgeS002G030082P06LogP3 : Rat := ((14489627731816684661423807818163235269371109843422518440281 : Rat) / 26152309953436932251522980241502741226981795648855367969356198131265881)
def q11EdgeS002G030082P06LogP4 : Rat := ((353245227949066628139483351207863606008539805899866650671357616260460403214241 : Rat) / 7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041)
def q11EdgeS002G030082P06LogP5 : Rat := ((8611828638964147210428283328734444873378694106204233863010227827579522681139560956012344505461801 : Rat) / 2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801)
def q11EdgeS002G030082P06LogP6 : Rat := ((209949311806631121796964477247550158097304972178999441226339725512281371635339475706114545094431095404143488963358961 : Rat) / 683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161)
theorem q11EdgeS002G030082P06LogH6_exact : hsum (q11EdgeS002G030082P06LogY ^ 2) 6 0 = q11EdgeS002G030082P06LogH6 := by
  have hBridge1 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt2 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge6 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge8 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082P06LogH5_exact : hsum (q11EdgeS002G030082P06LogY ^ 2) 5 1 = q11EdgeS002G030082P06LogH5 := by
  have hBridge1 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt2 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge6 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge8 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24379178988387809161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 296826965053090033940361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH6)) = q11EdgeS002G030082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 5 0 q11EdgeS002G030082P06LogH6 q11EdgeS002G030082P06LogH5 q11EdgeS002G030082P06LogH6_exact hBridge32
theorem q11EdgeS002G030082P06LogH4_exact : hsum (q11EdgeS002G030082P06LogY ^ 2) 4 2 = q11EdgeS002G030082P06LogH4 := by
  have hBridge1 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt2 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge6 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge8 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P06LogH4 = N3.frac (362812892021653984847380) (3265096615583990373343971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3265096615583990373343971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24379178988387809161 : Int) * (1 : Int) * (3265096615583990373343971 : Int) = (24379178988387809161 : Int) * 296826965053090033940361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH5) = N3.frac (24379178988387809161) (3265096615583990373343971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3265096615583990373343971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3265096615583990373343971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3265096615583990373343971 + (24379178988387809161 : Int) * 9) * (3265096615583990373343971 : Int) = (362812892021653984847380 : Int) * 9 * 3265096615583990373343971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH5)) = N3.frac (362812892021653984847380) (3265096615583990373343971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3265096615583990373343971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3265096615583990373343971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (362812892021653984847380 : Int) * 3265096615583990373343971 = (362812892021653984847380 : Int) * 3265096615583990373343971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH5)) = q11EdgeS002G030082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 4 1 q11EdgeS002G030082P06LogH5 q11EdgeS002G030082P06LogH4 q11EdgeS002G030082P06LogH5_exact hBridge32
theorem q11EdgeS002G030082P06LogH3_exact : hsum (q11EdgeS002G030082P06LogY ^ 2) 3 3 = q11EdgeS002G030082P06LogH3 := by
  have hBridge1 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt2 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge6 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge8 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P06LogH3 = N3.frac (969230634571948888901641263024465344073208850791) (6784181033062381586741737862883938585464070394717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P06LogH4 = N3.frac (362812892021653984847380) (3265096615583990373343971) := rfl
  have hInt19 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3265096615583990373343971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (969168719008911655248819694697705512209152913531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24379178988387809161 : Int) * (362812892021653984847380 : Int) * (969168719008911655248819694697705512209152913531 : Int) = (8845080433890521831652618108547409150848180 : Int) * 296826965053090033940361 * 3265096615583990373343971 := rfl
  have hBridge23 : ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH4) = N3.frac (8845080433890521831652618108547409150848180) (969168719008911655248819694697705512209152913531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (969168719008911655248819694697705512209152913531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6784181033062381586741737862883938585464070394717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 969168719008911655248819694697705512209152913531 + (8845080433890521831652618108547409150848180 : Int) * 7) * (6784181033062381586741737862883938585464070394717 : Int) = (969230634571948888901641263024465344073208850791 : Int) * 7 * 969168719008911655248819694697705512209152913531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH4)) = N3.frac (969230634571948888901641263024465344073208850791) (6784181033062381586741737862883938585464070394717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6784181033062381586741737862883938585464070394717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6784181033062381586741737862883938585464070394717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (969230634571948888901641263024465344073208850791 : Int) * 6784181033062381586741737862883938585464070394717 = (969230634571948888901641263024465344073208850791 : Int) * 6784181033062381586741737862883938585464070394717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH4)) = q11EdgeS002G030082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 3 2 q11EdgeS002G030082P06LogH4 q11EdgeS002G030082P06LogH3 q11EdgeS002G030082P06LogH4_exact hBridge32
theorem q11EdgeS002G030082P06LogH2_exact : hsum (q11EdgeS002G030082P06LogY ^ 2) 2 4 = q11EdgeS002G030082P06LogH2 := by
  have hBridge1 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt2 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge6 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge8 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P06LogH2 = N3.frac (2013846011650250074563498127016565972750377766270745824549559811266954592) (10068639332073218916836347392978555372387991324809316668202136280537364185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P06LogH3 = N3.frac (969230634571948888901641263024465344073208850791) (6784181033062381586741737862883938585464070394717) := rfl
  have hInt19 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6784181033062381586741737862883938585464070394717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2013727866414643783367269478595711074477598264961863333640427256107472837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24379178988387809161 : Int) * (969230634571948888901641263024465344073208850791 : Int) * (2013727866414643783367269478595711074477598264961863333640427256107472837 : Int) = (23629047121258239245729684170979654555900261776498181826511031896351 : Int) * 296826965053090033940361 * 6784181033062381586741737862883938585464070394717 := rfl
  have hBridge23 : ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH3) = N3.frac (23629047121258239245729684170979654555900261776498181826511031896351) (2013727866414643783367269478595711074477598264961863333640427256107472837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2013727866414643783367269478595711074477598264961863333640427256107472837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10068639332073218916836347392978555372387991324809316668202136280537364185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2013727866414643783367269478595711074477598264961863333640427256107472837 + (23629047121258239245729684170979654555900261776498181826511031896351 : Int) * 5) * (10068639332073218916836347392978555372387991324809316668202136280537364185 : Int) = (2013846011650250074563498127016565972750377766270745824549559811266954592 : Int) * 5 * 2013727866414643783367269478595711074477598264961863333640427256107472837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH3)) = N3.frac (2013846011650250074563498127016565972750377766270745824549559811266954592) (10068639332073218916836347392978555372387991324809316668202136280537364185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10068639332073218916836347392978555372387991324809316668202136280537364185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10068639332073218916836347392978555372387991324809316668202136280537364185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2013846011650250074563498127016565972750377766270745824549559811266954592 : Int) * 10068639332073218916836347392978555372387991324809316668202136280537364185 = (2013846011650250074563498127016565972750377766270745824549559811266954592 : Int) * 10068639332073218916836347392978555372387991324809316668202136280537364185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH3)) = q11EdgeS002G030082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 2 3 q11EdgeS002G030082P06LogH3 q11EdgeS002G030082P06LogH2 q11EdgeS002G030082P06LogH3_exact hBridge32
theorem q11EdgeS002G030082P06LogH1_exact : hsum (q11EdgeS002G030082P06LogY ^ 2) 1 5 = q11EdgeS002G030082P06LogH1 := by
  have hBridge1 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt2 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge6 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge8 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P06LogH1 = N3.frac (996263647630194783280468671813935814217344725559622099320701041035022443857942537341258157740907) (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P06LogH2 = N3.frac (2013846011650250074563498127016565972750377766270745824549559811266954592) (10068639332073218916836347392978555372387991324809316668202136280537364185) := rfl
  have hInt19 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10068639332073218916836347392978555372387991324809316668202136280537364185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24379178988387809161 : Int) * (2013846011650250074563498127016565972750377766270745824549559811266954592 : Int) * (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 : Int) = (49095912373072367754905146516796277940655156091523614588917875152551403041363268903348617312 : Int) * 296826965053090033940361 * 10068639332073218916836347392978555372387991324809316668202136280537364185 := rfl
  have hBridge23 : ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH2) = N3.frac (49095912373072367754905146516796277940655156091523614588917875152551403041363268903348617312) (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 + (49095912373072367754905146516796277940655156091523614588917875152551403041363268903348617312 : Int) * 3) * (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 : Int) = (996263647630194783280468671813935814217344725559622099320701041035022443857942537341258157740907 : Int) * 3 * 2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH2)) = N3.frac (996263647630194783280468671813935814217344725559622099320701041035022443857942537341258157740907) (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (996263647630194783280468671813935814217344725559622099320701041035022443857942537341258157740907 : Int) * 2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 = (996263647630194783280468671813935814217344725559622099320701041035022443857942537341258157740907 : Int) * 2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH2)) = q11EdgeS002G030082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 1 4 q11EdgeS002G030082P06LogH2 q11EdgeS002G030082P06LogH1 q11EdgeS002G030082P06LogH2_exact hBridge32
theorem q11EdgeS002G030082P06LogH0_exact : hsum (q11EdgeS002G030082P06LogY ^ 2) 0 6 = q11EdgeS002G030082P06LogH0 := by
  have hBridge1 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt2 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge6 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge8 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P06LogH0 = N3.frac (887134313874162058312550862667041231244486461561687761140319765026388735146968787544116834156566466919306300895522802412) (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P06LogH1 = N3.frac (996263647630194783280468671813935814217344725559622099320701041035022443857942537341258157740907) (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785) := rfl
  have hInt19 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24379178988387809161 : Int) * (996263647630194783280468671813935814217344725559622099320701041035022443857942537341258157740907 : Int) * (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 : Int) = (24288089785200640824220681031849147230851108994735245954646736194845364676065580988830124563273233979300022799049027 : Int) * 296826965053090033940361 * 2988643655153465132738141300002257053818212211210591727118336369479609677364703522217064427370785 := rfl
  have hBridge23 : ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH1) = N3.frac (24288089785200640824220681031849147230851108994735245954646736194845364676065580988830124563273233979300022799049027) (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 + (24288089785200640824220681031849147230851108994735245954646736194845364676065580988830124563273233979300022799049027 : Int) * 1) * (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 : Int) = (887134313874162058312550862667041231244486461561687761140319765026388735146968787544116834156566466919306300895522802412 : Int) * 1 * 887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH1)) = N3.frac (887134313874162058312550862667041231244486461561687761140319765026388735146968787544116834156566466919306300895522802412) (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (887134313874162058312550862667041231244486461561687761140319765026388735146968787544116834156566466919306300895522802412 : Int) * 887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 = (887134313874162058312550862667041231244486461561687761140319765026388735146968787544116834156566466919306300895522802412 : Int) * 887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P06LogY ^ 2) * q11EdgeS002G030082P06LogH1)) = q11EdgeS002G030082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 0 5 q11EdgeS002G030082P06LogH1 q11EdgeS002G030082P06LogH0 q11EdgeS002G030082P06LogH1_exact hBridge32
theorem q11EdgeS002G030082P06LogP0_exact : (q11EdgeS002G030082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P06LogP0 := by
  have hBridge1 : q11EdgeS002G030082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082P06LogP1_exact : (q11EdgeS002G030082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P06LogP1 := by
  have hBridge1 : q11EdgeS002G030082P06LogP1 = N3.frac (24379178988387809161) (296826965053090033940361) := rfl
  have hBridge2 : q11EdgeS002G030082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt4 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge8 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge10 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24379178988387809161 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 1 * 296826965053090033940361 := rfl
  have hBridge15 : (q11EdgeS002G030082P06LogP0 * (q11EdgeS002G030082P06LogY ^ 2)) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24379178988387809161 : Int) * 296826965053090033940361 = (24379178988387809161 : Int) * 296826965053090033940361 := rfl
  have hBridge19 : (q11EdgeS002G030082P06LogP0 * (q11EdgeS002G030082P06LogY ^ 2)) = q11EdgeS002G030082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 0 q11EdgeS002G030082P06LogP0 q11EdgeS002G030082P06LogP1 q11EdgeS002G030082P06LogP0_exact hBridge19
theorem q11EdgeS002G030082P06LogP2_exact : (q11EdgeS002G030082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P06LogP2 := by
  have hBridge1 : q11EdgeS002G030082P06LogP2 = N3.frac (594344368147849642042560614081355523921) (88106247182628332295347244972518682928104810321) := rfl
  have hBridge2 : q11EdgeS002G030082P06LogP1 = N3.frac (24379178988387809161) (296826965053090033940361) := rfl
  have hBridge3 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt4 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge8 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge10 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge9.trans hBridge8
  have hInt11 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88106247182628332295347244972518682928104810321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24379178988387809161 : Int) * (24379178988387809161 : Int) * (88106247182628332295347244972518682928104810321 : Int) = (594344368147849642042560614081355523921 : Int) * 296826965053090033940361 * 296826965053090033940361 := rfl
  have hBridge15 : (q11EdgeS002G030082P06LogP1 * (q11EdgeS002G030082P06LogY ^ 2)) = N3.frac (594344368147849642042560614081355523921) (88106247182628332295347244972518682928104810321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88106247182628332295347244972518682928104810321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88106247182628332295347244972518682928104810321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (594344368147849642042560614081355523921 : Int) * 88106247182628332295347244972518682928104810321 = (594344368147849642042560614081355523921 : Int) * 88106247182628332295347244972518682928104810321 := rfl
  have hBridge19 : (q11EdgeS002G030082P06LogP1 * (q11EdgeS002G030082P06LogY ^ 2)) = q11EdgeS002G030082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 1 q11EdgeS002G030082P06LogP1 q11EdgeS002G030082P06LogP2 q11EdgeS002G030082P06LogP1_exact hBridge19
theorem q11EdgeS002G030082P06LogP3_exact : (q11EdgeS002G030082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P06LogP3 := by
  have hBridge1 : q11EdgeS002G030082P06LogP3 = N3.frac (14489627731816684661423807818163235269371109843422518440281) (26152309953436932251522980241502741226981795648855367969356198131265881) := rfl
  have hBridge2 : q11EdgeS002G030082P06LogP2 = N3.frac (594344368147849642042560614081355523921) (88106247182628332295347244972518682928104810321) := rfl
  have hBridge3 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt4 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge8 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge10 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge9.trans hBridge8
  have hInt11 : (88106247182628332295347244972518682928104810321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26152309953436932251522980241502741226981795648855367969356198131265881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (594344368147849642042560614081355523921 : Int) * (24379178988387809161 : Int) * (26152309953436932251522980241502741226981795648855367969356198131265881 : Int) = (14489627731816684661423807818163235269371109843422518440281 : Int) * 88106247182628332295347244972518682928104810321 * 296826965053090033940361 := rfl
  have hBridge15 : (q11EdgeS002G030082P06LogP2 * (q11EdgeS002G030082P06LogY ^ 2)) = N3.frac (14489627731816684661423807818163235269371109843422518440281) (26152309953436932251522980241502741226981795648855367969356198131265881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26152309953436932251522980241502741226981795648855367969356198131265881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26152309953436932251522980241502741226981795648855367969356198131265881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14489627731816684661423807818163235269371109843422518440281 : Int) * 26152309953436932251522980241502741226981795648855367969356198131265881 = (14489627731816684661423807818163235269371109843422518440281 : Int) * 26152309953436932251522980241502741226981795648855367969356198131265881 := rfl
  have hBridge19 : (q11EdgeS002G030082P06LogP2 * (q11EdgeS002G030082P06LogY ^ 2)) = q11EdgeS002G030082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 2 q11EdgeS002G030082P06LogP2 q11EdgeS002G030082P06LogP3 q11EdgeS002G030082P06LogP2_exact hBridge19
theorem q11EdgeS002G030082P06LogP4_exact : (q11EdgeS002G030082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P06LogP4 := by
  have hBridge1 : q11EdgeS002G030082P06LogP4 = N3.frac (353245227949066628139483351207863606008539805899866650671357616260460403214241) (7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041) := rfl
  have hBridge2 : q11EdgeS002G030082P06LogP3 = N3.frac (14489627731816684661423807818163235269371109843422518440281) (26152309953436932251522980241502741226981795648855367969356198131265881) := rfl
  have hBridge3 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt4 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge8 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge10 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge9.trans hBridge8
  have hInt11 : (26152309953436932251522980241502741226981795648855367969356198131265881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14489627731816684661423807818163235269371109843422518440281 : Int) * (24379178988387809161 : Int) * (7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041 : Int) = (353245227949066628139483351207863606008539805899866650671357616260460403214241 : Int) * 26152309953436932251522980241502741226981795648855367969356198131265881 * 296826965053090033940361 := rfl
  have hBridge15 : (q11EdgeS002G030082P06LogP3 * (q11EdgeS002G030082P06LogY ^ 2)) = N3.frac (353245227949066628139483351207863606008539805899866650671357616260460403214241) (7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353245227949066628139483351207863606008539805899866650671357616260460403214241 : Int) * 7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041 = (353245227949066628139483351207863606008539805899866650671357616260460403214241 : Int) * 7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041 := rfl
  have hBridge19 : (q11EdgeS002G030082P06LogP3 * (q11EdgeS002G030082P06LogY ^ 2)) = q11EdgeS002G030082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 3 q11EdgeS002G030082P06LogP3 q11EdgeS002G030082P06LogP4 q11EdgeS002G030082P06LogP3_exact hBridge19
theorem q11EdgeS002G030082P06LogP5_exact : (q11EdgeS002G030082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P06LogP5 := by
  have hBridge1 : q11EdgeS002G030082P06LogP5 = N3.frac (8611828638964147210428283328734444873378694106204233863010227827579522681139560956012344505461801) (2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801) := rfl
  have hBridge2 : q11EdgeS002G030082P06LogP4 = N3.frac (353245227949066628139483351207863606008539805899866650671357616260460403214241) (7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041) := rfl
  have hBridge3 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt4 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge8 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge10 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge9.trans hBridge8
  have hInt11 : (7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (353245227949066628139483351207863606008539805899866650671357616260460403214241 : Int) * (24379178988387809161 : Int) * (2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801 : Int) = (8611828638964147210428283328734444873378694106204233863010227827579522681139560956012344505461801 : Int) * 7762710792606402942176990389616252087839512236910627862645029531115869291856372784979388123041 * 296826965053090033940361 := rfl
  have hBridge15 : (q11EdgeS002G030082P06LogP4 * (q11EdgeS002G030082P06LogY ^ 2)) = N3.frac (8611828638964147210428283328734444873378694106204233863010227827579522681139560956012344505461801) (2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8611828638964147210428283328734444873378694106204233863010227827579522681139560956012344505461801 : Int) * 2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801 = (8611828638964147210428283328734444873378694106204233863010227827579522681139560956012344505461801 : Int) * 2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801 := rfl
  have hBridge19 : (q11EdgeS002G030082P06LogP4 * (q11EdgeS002G030082P06LogY ^ 2)) = q11EdgeS002G030082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 4 q11EdgeS002G030082P06LogP4 q11EdgeS002G030082P06LogP5 q11EdgeS002G030082P06LogP4_exact hBridge19
theorem q11EdgeS002G030082P06LogP6_exact : (q11EdgeS002G030082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P06LogP6 := by
  have hBridge1 : q11EdgeS002G030082P06LogP6 = N3.frac (209949311806631121796964477247550158097304972178999441226339725512281371635339475706114545094431095404143488963358961) (683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161) := rfl
  have hBridge2 : q11EdgeS002G030082P06LogP5 = N3.frac (8611828638964147210428283328734444873378694106204233863010227827579522681139560956012344505461801) (2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801) := rfl
  have hBridge3 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hInt4 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge8 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge10 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge9.trans hBridge8
  have hInt11 : (2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8611828638964147210428283328734444873378694106204233863010227827579522681139560956012344505461801 : Int) * (24379178988387809161 : Int) * (683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161 : Int) = (209949311806631121796964477247550158097304972178999441226339725512281371635339475706114545094431095404143488963358961 : Int) * 2304181885154225604342147122041582810642222364812189677647701605948555557876084992112020789693514788793057145123957801 * 296826965053090033940361 := rfl
  have hBridge15 : (q11EdgeS002G030082P06LogP5 * (q11EdgeS002G030082P06LogY ^ 2)) = N3.frac (209949311806631121796964477247550158097304972178999441226339725512281371635339475706114545094431095404143488963358961) (683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (209949311806631121796964477247550158097304972178999441226339725512281371635339475706114545094431095404143488963358961 : Int) * 683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161 = (209949311806631121796964477247550158097304972178999441226339725512281371635339475706114545094431095404143488963358961 : Int) * 683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161 := rfl
  have hBridge19 : (q11EdgeS002G030082P06LogP5 * (q11EdgeS002G030082P06LogY ^ 2)) = q11EdgeS002G030082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06LogY ^ 2) 5 q11EdgeS002G030082P06LogP5 q11EdgeS002G030082P06LogP6 q11EdgeS002G030082P06LogP5_exact hBridge19
def q11EdgeS002G030082P06LogPositive : QI := ⟨((92774217405 : Rat) / 137438953472), ((371096869621 : Rat) / 549755813888)⟩
theorem q11EdgeS002G030082P06LogPositive_exact : logPos q11EdgeS002G030082P06LogArgument q11EdgeS002G030082P06LogK = q11EdgeS002G030082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082P06LogArgument q11EdgeS002G030082P06LogK q11EdgeS002G030082P06LogDown q11EdgeS002G030082P06LogUp q11EdgeS002G030082P06LogY q11EdgeS002G030082P06LogH0 q11EdgeS002G030082P06LogP6 q11EdgeS002G030082P06LogPositive
    q11EdgeS002G030082P06LogDown_exact q11EdgeS002G030082P06LogUp_exact q11EdgeS002G030082P06LogY_exact q11EdgeS002G030082P06LogH0_exact q11EdgeS002G030082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P06LogDown = N3.frac (269940379325) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G030082P06LogUp = N3.frac (1079761517301) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082P06LogY = N3.frac (-4937527619) (544818286269) := rfl
  have hBridge7 : q11EdgeS002G030082P06LogH0 = N3.frac (887134313874162058312550862667041231244486461561687761140319765026388735146968787544116834156566466919306300895522802412) (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385) := rfl
  have hBridge8 : q11EdgeS002G030082P06LogP6 = N3.frac (209949311806631121796964477247550158097304972178999441226339725512281371635339475706114545094431095404143488963358961) (683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (269940379325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269940379324 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (544818286269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544818286268 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4937527619 : Int) * 1 < (0 : Int) * 544818286269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4937527618 rfl
  have hBridge16 : q11EdgeS002G030082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G030082P06LogY) = N3.frac (4937527619) (544818286269) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4937527619) (544818286269))
  have hInt18 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4937527619 : Int) * (887134313874162058312550862667041231244486461561687761140319765026388735146968787544116834156566466919306300895522802412 : Int) * (483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565 : Int) = (-4380250176516290053400108418760792080281417645432415192884603774309384643618634412630020049610889500623324704992368270353529817028 : Int) * 544818286269 * 887110025784376857671726641986009382097255610452693025894365118290193889782292721963128004032003193685327000872723753385 := rfl
  have hBridge22 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogH0) = N3.frac (-4380250176516290053400108418760792080281417645432415192884603774309384643618634412630020049610889500623324704992368270353529817028) (483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4380250176516290053400108418760792080281417645432415192884603774309384643618634412630020049610889500623324704992368270353529817028 : Int) * (483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565 : Int) = (-8760500353032580106800216837521584160562835290864830385769207548618769287237268825260040099221779001246649409984736540707059634056 : Int) * 1 * 483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogH0)) = N3.frac (-8760500353032580106800216837521584160562835290864830385769207548618769287237268825260040099221779001246649409984736540707059634056) (483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372624825274122042192284665834056696560225316565394235869812526251715573041783757388720743003491152484238420866282574687540347237866083286872851116003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4937527619 : Int) * (209949311806631121796964477247550158097304972178999441226339725512281371635339475706114545094431095404143488963358961 : Int) * (372624825274122042192284665834056696560225316565394235869812526251715573041783757388720743003491152484238420866282574687540347237866083286872851116003309 : Int) = (1036630525635283951217465016771676005693259789599836352840619624993768196148691857739920093581374496650382443795606548948643859 : Int) * 544818286269 * 683943315900636437549773180948569907003929034021698246960043660905067030474672295032024486123574357629025907298703637168648683791607514706161 := rfl
  have hBridge32 : ((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) = N3.frac (1036630525635283951217465016771676005693259789599836352840619624993768196148691857739920093581374496650382443795606548948643859) (372624825274122042192284665834056696560225316565394235869812526251715573041783757388720743003491152484238420866282574687540347237866083286872851116003309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (544818286269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4937527619 : Int) * (-4937527619 : Int) * (296826965053090033940361 : Int) = (24379178988387809161 : Int) * 544818286269 * 544818286269 := rfl
  have hBridge37 : (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) = N3.frac (24379178988387809161) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G030082P06LogY ^ 2) = (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogY) := pow_two q11EdgeS002G030082P06LogY
  have hBridge39 : (q11EdgeS002G030082P06LogY ^ 2) = N3.frac (24379178988387809161) (296826965053090033940361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 296826965053090033940361 - (24379178988387809161 : Int) * 1) * (296826965053090033940361 : Int) = (296802585874101646131200 : Int) * 1 * 296826965053090033940361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2)) = N3.frac (296802585874101646131200) (296826965053090033940361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (372624825274122042192284665834056696560225316565394235869812526251715573041783757388720743003491152484238420866282574687540347237866083286872851116003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (296826965053090033940361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (372594220617603555900115355687737901609831952886768303818716912869895770920026023511421813284307168338422565393715686035207622813927307182512613936332800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (296802585874101646131200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1036630525635283951217465016771676005693259789599836352840619624993768196148691857739920093581374496650382443795606548948643859 : Int) * 296826965053090033940361 * (372594220617603555900115355687737901609831952886768303818716912869895770920026023511421813284307168338422565393715686035207622813927307182512613936332800 : Int) = (1036630525635283951217465016771676005693259789599836352840619624993768196148691857739920093581374496650382443795606548948643859 : Int) * 372624825274122042192284665834056696560225316565394235869812526251715573041783757388720743003491152484238420866282574687540347237866083286872851116003309 * (296802585874101646131200 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) / ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2))) = N3.frac (1036630525635283951217465016771676005693259789599836352840619624993768196148691857739920093581374496650382443795606548948643859) (372594220617603555900115355687737901609831952886768303818716912869895770920026023511421813284307168338422565393715686035207622813927307182512613936332800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (372594220617603555900115355687737901609831952886768303818716912869895770920026023511421813284307168338422565393715686035207622813927307182512613936332800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (186297110308801777950057677843868950804915976443384151909358456434947885460013011755710906642153584169211282696857843017603811406963653591256306968166400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1036630525635283951217465016771676005693259789599836352840619624993768196148691857739920093581374496650382443795606548948643859 : Int) * (186297110308801777950057677843868950804915976443384151909358456434947885460013011755710906642153584169211282696857843017603811406963653591256306968166400 : Int) = (1036630525635283951217465016771676005693259789599836352840619624993768196148691857739920093581374496650382443795606548948643859 : Int) * 1 * 372594220617603555900115355687737901609831952886768303818716912869895770920026023511421813284307168338422565393715686035207622813927307182512613936332800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) / ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2)))) = N3.frac (1036630525635283951217465016771676005693259789599836352840619624993768196148691857739920093581374496650382443795606548948643859) (186297110308801777950057677843868950804915976443384151909358456434947885460013011755710906642153584169211282696857843017603811406963653591256306968166400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G030082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G030082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G030082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G030082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1079761517301 : Int) * 274877906944 - (269940379325 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G030082P06LogUp - q11EdgeS002G030082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079761517300 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (269940379325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1079761517300 : Int) = (1 : Int) * 1099511627776 * (269940379325 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G030082P06LogUp - q11EdgeS002G030082P06LogDown) / q11EdgeS002G030082P06LogDown) = N3.frac (1) (1079761517300) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (186297110308801777950057677843868950804915976443384151909358456434947885460013011755710906642153584169211282696857843017603811406963653591256306968166400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14344877493777736902154441193977909211978530186140579697020601145490987180421001905189739811445825981029268767658053912355493478336201326526735636548812800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8760500353032580106800216837521584160562835290864830385769207548618769287237268825260040099221779001246649409984736540707059634056 : Int) * 186297110308801777950057677843868950804915976443384151909358456434947885460013011755710906642153584169211282696857843017603811406963653591256306968166400 - (1036630525635283951217465016771676005693259789599836352840619624993768196148691857739920093581374496650382443795606548948643859 : Int) * 483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565) * (14344877493777736902154441193977909211978530186140579697020601145490987180421001905189739811445825981029268767658053912355493478336201326526735636548812800 : Int) = (-260013915833105014443661824344123575216546673106430591431105339151474693682083187380133044704400862899133183226649637970032289562984082146631617061991863 : Int) * 483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565 * 186297110308801777950057677843868950804915976443384151909358456434947885460013011755710906642153584169211282696857843017603811406963653591256306968166400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) / ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2))))) = N3.frac (-260013915833105014443661824344123575216546673106430591431105339151474693682083187380133044704400862899133183226649637970032289562984082146631617061991863) (14344877493777736902154441193977909211978530186140579697020601145490987180421001905189739811445825981029268767658053912355493478336201326526735636548812800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G030082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14344877493777736902154441193977909211978530186140579697020601145490987180421001905189739811445825981029268767658053912355493478336201326526735636548812800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (273606824756197679560746024970586952437944987986384958210384390744991057976169622520251079777637977238259673455391958472356671873783136873755181056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-260013915833105014443661824344123575216546673106430591431105339151474693682083187380133044704400862899133183226649637970032289562984082146631617061991863 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14344877493777736902154441193977909211978530186140579697020601145490987180421001905189739811445825981029268767658053912355493478336201326526735636548812800) * (273606824756197679560746024970586952437944987986384958210384390744991057976169622520251079777637977238259673455391958472356671873783136873755181056000000000000000000000 : Int) = (184690427292952494294528186714942642319585514769093323458926014905134609361232394163177123768989953907695660164226095350393075043871100507246479456934766723598278757477 : Int) * 14344877493777736902154441193977909211978530186140579697020601145490987180421001905189739811445825981029268767658053912355493478336201326526735636548812800 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) / ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2))))) + ((q11EdgeS002G030082P06LogK : Rat) * L2.lo)) = N3.frac (184690427292952494294528186714942642319585514769093323458926014905134609361232394163177123768989953907695660164226095350393075043871100507246479456934766723598278757477) (273606824756197679560746024970586952437944987986384958210384390744991057976169622520251079777637977238259673455391958472356671873783136873755181056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (186297110308801777950057677843868950804915976443384151909358456434947885460013011755710906642153584169211282696857843017603811406963653591256306968166400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8760500353032580106800216837521584160562835290864830385769207548618769287237268825260040099221779001246649409984736540707059634056 : Int) * 186297110308801777950057677843868950804915976443384151909358456434947885460013011755710906642153584169211282696857843017603811406963653591256306968166400 + (1036630525635283951217465016771676005693259789599836352840619624993768196148691857739920093581374496650382443795606548948643859 : Int) * 483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565) * (4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600 : Int) = (-86671305277701671481220554901007542460939395205606002864333487463155698435761616641570265221366218666862363759651742146119935134695912541074359656945859 : Int) * 483313763979892602110773434461047734228382410774881657663696044770634902458923790281662696563398502214774739066350822705465087770565 * 186297110308801777950057677843868950804915976443384151909358456434947885460013011755710906642153584169211282696857843017603811406963653591256306968166400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) / ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2))))) = N3.frac (-86671305277701671481220554901007542460939395205606002864333487463155698435761616641570265221366218666862363759651742146119935134695912541074359656945859) (4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1079761517300 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-86671305277701671481220554901007542460939395205606002864333487463155698435761616641570265221366218666862363759651742146119935134695912541074359656945859 : Int) * 1079761517300 + (1 : Int) * 4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600) * (4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600 : Int) = (-86671305273273262286553244975336902524351023142873624732579344022225901574376168690173512874451863658344031690045681191886526371852890050526421040535747 : Int) * 4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600 * 1079761517300 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) / ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2))))) + ((q11EdgeS002G030082P06LogUp - q11EdgeS002G030082P06LogDown) / q11EdgeS002G030082P06LogDown)) = N3.frac (-86671305273273262286553244975336902524351023142873624732579344022225901574376168690173512874451863658344031690045681191886526371852890050526421040535747) (4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G030082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (91202274918732559853582008323528984145981662662128319403461463581663685992056540840083693259212659079419891151797319490785557291261045624585060352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-86671305273273262286553244975336902524351023142873624732579344022225901574376168690173512874451863658344031690045681191886526371852890050526421040535747 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600) * (91202274918732559853582008323528984145981662662128319403461463581663685992056540840083693259212659079419891151797319490785557291261045624585060352000000000000000000000 : Int) = (61563475764401963300497095505728883172294191243474500423486621141619739379464189081557491810614819649156475420545803885663925374827020137670720860611358139831010010761 : Int) * 4781625831259245634051480397992636403992843395380193232340200381830329060140333968396579937148608660343089589219351304118497826112067108842245212182937600 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) / ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2))))) + ((q11EdgeS002G030082P06LogUp - q11EdgeS002G030082P06LogDown) / q11EdgeS002G030082P06LogDown)) + ((q11EdgeS002G030082P06LogK : Rat) * L2.hi)) = N3.frac (61563475764401963300497095505728883172294191243474500423486621141619739379464189081557491810614819649156475420545803885663925374827020137670720860611358139831010010761) (91202274918732559853582008323528984145981662662128319403461463581663685992056540840083693259212659079419891151797319490785557291261045624585060352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (273606824756197679560746024970586952437944987986384958210384390744991057976169622520251079777637977238259673455391958472356671873783136873755181056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (742193739240 : Int) * 273606824756197679560746024970586952437944987986384958210384390744991057976169622520251079777637977238259673455391958472356671873783136873755181056000000000000000000000 ≤ (184690427292952494294528186714942642319585514769093323458926014905134609361232394163177123768989953907695660164226095350393075043871100507246479456934766723598278757477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133417057014626347973901511807589054364758507721099760343229939465558344972059191235286350947711928420424583582078549959992649857994263063838014270381748545339000881152 rfl
  have hInt115 : (184690427292952494294528186714942642319585514769093323458926014905134609361232394163177123768989953907695660164226095350393075043871100507246479456934766723598278757477 : Int) * 1099511627776 < ((742193739240 : Int)+1) * 273606824756197679560746024970586952437944987986384958210384390744991057976169622520251079777637977238259673455391958472356671873783136873755181056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140189767741571331586844513162997898073186480265285197867154451279432713004110431284964728829926048817835089873313408512364022015788873809917166785618251454660999118847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) / ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2))))) + ((q11EdgeS002G030082P06LogK : Rat) * L2.lo))) = N3.frac (742193739240) 1099511627776 := root129_rdn_cert (742193739240 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (91202274918732559853582008323528984145981662662128319403461463581663685992056540840083693259212659079419891151797319490785557291261045624585060352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((742193739242 : Int)-1) * 91202274918732559853582008323528984145981662662128319403461463581663685992056540840083693259212659079419891151797319490785557291261045624585060352000000000000000000000 < (61563475764401963300497095505728883172294191243474500423486621141619739379464189081557491810614819649156475420545803885663925374827020137670720860611358139831010010761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46140549513904683981735845959383662638801721161937978459019396180242014169580526572580154035507711909588094065945568878781061643577648829578318007701238493978386497535 rfl
  have hInt119 : (61563475764401963300497095505728883172294191243474500423486621141619739379464189081557491810614819649156475420545803885663925374827020137670720860611358139831010010761 : Int) * 1099511627776 ≤ (742193739242 : Int) * 91202274918732559853582008323528984145981662662128319403461463581663685992056540840083693259212659079419891151797319490785557291261045624585060352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45061725404827875871846162364145321507179941500190340944442067401421671822476014267503539223704947169831797085851750612004495647683396795006742344298761506021613502464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) / ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2))))) + ((q11EdgeS002G030082P06LogUp - q11EdgeS002G030082P06LogDown) / q11EdgeS002G030082P06LogDown)) + ((q11EdgeS002G030082P06LogK : Rat) * L2.hi))) = N3.frac (742193739242) 1099511627776 := root129_rup_cert (742193739242 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G030082P06LogPositive.lo = N3.frac (92774217405) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G030082P06LogPositive.hi = N3.frac (371096869621) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (742193739240 : Int) * 137438953472 = (92774217405 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) / ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2))))) + ((q11EdgeS002G030082P06LogK : Rat) * L2.lo))) = q11EdgeS002G030082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (742193739242 : Int) * 549755813888 = (371096869621 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G030082P06LogY * q11EdgeS002G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P06LogY) * q11EdgeS002G030082P06LogP6) / ((1 : Rat) - (q11EdgeS002G030082P06LogY ^ 2))))) + ((q11EdgeS002G030082P06LogUp - q11EdgeS002G030082P06LogDown) / q11EdgeS002G030082P06LogDown)) + ((q11EdgeS002G030082P06LogK : Rat) * L2.hi))) = q11EdgeS002G030082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G030082P06LogValue : QI := ⟨((92774217405 : Rat) / 137438953472), ((371096869621 : Rat) / 549755813888)⟩
theorem q11EdgeS002G030082P06LogValue_exact : logI q11EdgeS002G030082P06LogArgument = q11EdgeS002G030082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082P06LogArgument q11EdgeS002G030082P06LogK q11EdgeS002G030082P06LogPositive q11EdgeS002G030082P06LogValue q11EdgeS002G030082P06LogK_exact q11EdgeS002G030082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P06LogArgument = N3.frac (194582865476524629353876310638846104210561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (194582865476524629353876310638846104210561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194582865476524629353876310638846104210560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P06LogPositive.lo = N3.frac (92774217405) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G030082P06LogPositive.hi = N3.frac (371096869621) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G030082P06LogValue.lo = N3.frac (92774217405) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G030082P06LogValue.hi = N3.frac (371096869621) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (92774217405 : Int) * 137438953472 = (92774217405 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G030082P06LogPositive.lo = q11EdgeS002G030082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (371096869621 : Int) * 549755813888 = (371096869621 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G030082P06LogPositive.hi = q11EdgeS002G030082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082P06AtanMagnitude : Rat := ((436905755134910742081 : Rat) / 60796600287500000000)
def q11EdgeS002G030082P06AtanReduced : Rat := ((60796600287500000000 : Rat) / 436905755134910742081)
def q11EdgeS002G030082P06AtanRatio : Rat := ((-193719353984910742081 : Rat) / 1808419620827142968324)
def q11EdgeS002G030082P06AtanDown : Rat := ((-117780563637 : Rat) / 1099511627776)
def q11EdgeS002G030082P06AtanUp : Rat := ((-29445140909 : Rat) / 274877906944)
def q11EdgeS002G030082P06AtanIndex : Nat := 1
theorem q11EdgeS002G030082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082P06AtanArgument = q11EdgeS002G030082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082P06AtanArgument = N3.frac (436905755134910742081) (60796600287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (0 : Int) * 60796600287500000000 ≤ (436905755134910742081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436905755134910742081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082P06AtanMagnitude = N3.frac (436905755134910742081) (60796600287500000000) := rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (436905755134910742081 : Int) * 60796600287500000000 = (436905755134910742081 : Int) * 60796600287500000000 := rfl
  have hBridge11 : q11EdgeS002G030082P06AtanArgument = q11EdgeS002G030082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082P06AtanMagnitude = q11EdgeS002G030082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G030082P06AtanMagnitude = N3.frac (436905755134910742081) (60796600287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (1 : Int) * 60796600287500000000 < (436905755134910742081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376109154847410742080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (436905755134910742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (436905755134910742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60796600287500000000 * (436905755134910742081 : Int) = (60796600287500000000 : Int) * 1 * (436905755134910742081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082P06AtanMagnitude) = N3.frac (60796600287500000000) (436905755134910742081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082P06AtanReduced = N3.frac (60796600287500000000) (436905755134910742081) := rfl
  have hInt14 : (436905755134910742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (436905755134910742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60796600287500000000 : Int) * 436905755134910742081 = (60796600287500000000 : Int) * 436905755134910742081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082P06AtanMagnitude) = q11EdgeS002G030082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082P06AtanIndex_exact : atIdx q11EdgeS002G030082P06AtanReduced = q11EdgeS002G030082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G030082P06AtanReduced = N3.frac (60796600287500000000) (436905755134910742081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (436905755134910742081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436905755134910742080 rfl
  have hInt12 : (1 : Int) * 436905755134910742081 ≤ (60796600287500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49467047165089257919 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G030082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (436905755134910742081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436905755134910742080 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (60796600287500000000 : Int) * 8 < (3 : Int) * 436905755134910742081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824344463104732226242 rfl
  have hBridge25 : q11EdgeS002G030082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G030082P06AtanIndex]
theorem q11EdgeS002G030082P06AtanRatio_exact : (q11EdgeS002G030082P06AtanReduced - (q11EdgeS002G030082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082P06AtanReduced * ((q11EdgeS002G030082P06AtanIndex : Rat) / 4)) = q11EdgeS002G030082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G030082P06AtanReduced = N3.frac (60796600287500000000) (436905755134910742081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G030082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G030082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G030082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (436905755134910742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1747623020539642968324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60796600287500000000 : Int) * 4 - (1 : Int) * 436905755134910742081) * (1747623020539642968324 : Int) = (-193719353984910742081 : Int) * 436905755134910742081 * 4 := rfl
  have hBridge16 : (q11EdgeS002G030082P06AtanReduced - ((q11EdgeS002G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-193719353984910742081) (1747623020539642968324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (436905755134910742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (436905755134910742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60796600287500000000 : Int) * (1 : Int) * (436905755134910742081 : Int) = (15199150071875000000 : Int) * 436905755134910742081 * 4 := rfl
  have hBridge22 : (q11EdgeS002G030082P06AtanReduced * ((q11EdgeS002G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (15199150071875000000) (436905755134910742081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (436905755134910742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (436905755134910742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 436905755134910742081 + (15199150071875000000 : Int) * 1) * (436905755134910742081 : Int) = (452104905206785742081 : Int) * 1 * 436905755134910742081 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082P06AtanReduced * ((q11EdgeS002G030082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (452104905206785742081) (436905755134910742081) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1747623020539642968324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (436905755134910742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1808419620827142968324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (452104905206785742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-193719353984910742081 : Int) * 436905755134910742081 * (1808419620827142968324 : Int) = (-193719353984910742081 : Int) * 1747623020539642968324 * (452104905206785742081 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P06AtanReduced - ((q11EdgeS002G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P06AtanReduced * ((q11EdgeS002G030082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-193719353984910742081) (1808419620827142968324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082P06AtanRatio = N3.frac (-193719353984910742081) (1808419620827142968324) := rfl
  have hInt35 : (1808419620827142968324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1808419620827142968324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-193719353984910742081 : Int) * 1808419620827142968324 = (-193719353984910742081 : Int) * 1808419620827142968324 := rfl
  have hBridge38 : ((q11EdgeS002G030082P06AtanReduced - ((q11EdgeS002G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P06AtanReduced * ((q11EdgeS002G030082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082P06AtanDown_exact : rdn q11EdgeS002G030082P06AtanRatio = q11EdgeS002G030082P06AtanDown := by
  have hBridge1 : q11EdgeS002G030082P06AtanRatio = N3.frac (-193719353984910742081) (1808419620827142968324) := rfl
  have hInt2 : 0 < (1808419620827142968324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-117780563637 : Int) * 1808419620827142968324 ≤ (-193719353984910742081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1566360790033545592532 rfl
  have hInt4 : (-193719353984910742081 : Int) * 1099511627776 < ((-117780563637 : Int)+1) * 1808419620827142968324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242058830793597375791 rfl
  have hBridge5 : (rdn q11EdgeS002G030082P06AtanRatio) = N3.frac (-117780563637) 1099511627776 := root129_rdn_cert (-117780563637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117780563637 : Int) * 1099511627776 = (-117780563637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082P06AtanRatio) = q11EdgeS002G030082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082P06AtanUp_exact : rup q11EdgeS002G030082P06AtanRatio = q11EdgeS002G030082P06AtanUp := by
  have hBridge1 : q11EdgeS002G030082P06AtanRatio = N3.frac (-193719353984910742081) (1808419620827142968324) := rfl
  have hInt2 : 0 < (1808419620827142968324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-117780563636 : Int)-1) * 1808419620827142968324 < (-193719353984910742081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566360790033545592531 rfl
  have hInt4 : (-193719353984910742081 : Int) * 1099511627776 ≤ (-117780563636 : Int) * 1808419620827142968324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242058830793597375792 rfl
  have hBridge5 : (rup q11EdgeS002G030082P06AtanRatio) = N3.frac (-117780563636) 1099511627776 := root129_rup_cert (-117780563636 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P06AtanUp = N3.frac (-29445140909) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117780563636 : Int) * 274877906944 = (-29445140909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082P06AtanRatio) = q11EdgeS002G030082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082P06AtanH0 : Rat := ((90035411827129452335631139295668756406592646502473759764786751285838398396287945661276436045372406186460991951841344515487 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G030082P06AtanH1 : Rat := ((74249014278674159508362866716726100124177763394031934479665869276651772686385868425068100272192251 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G030082P06AtanH2 : Rat := ((12267454028760274946448238519309448439901825320761570512911019390923988687 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G030082P06AtanH3 : Rat := ((1448580349698127431454326021593806927937863397221 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G030082P06AtanH4 : Rat := ((1197575787747734205614365 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G030082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P06AtanP1 : Rat := ((13872261170649406667769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G030082P06AtanP2 : Rat := ((192439629986707246702083707479602836343437361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G030082P06AtanP3 : Rat := ((2669572806758738133439293256204257788772165106812925075078389117609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G030082P06AtanP4 : Rat := ((37033011189420794947512115083045269216816168623906238977084147695024414765860812930644321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G030082P06AtanP5 : Rat := ((513731603155227092934878351883119087421472920020658953128037502738629794664964844096608148155462765806753589849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G030082P06AtanP6 : Rat := ((7126618970585727012385156612379097527936525205333681724739411064935337553395822752882756455536944138090804486737105145109517633876881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G030082P06AtanH6_exact : hsum (-q11EdgeS002G030082P06AtanDown ^ 2) 6 0 = q11EdgeS002G030082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge8 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (-13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082P06AtanH5_exact : hsum (-q11EdgeS002G030082P06AtanDown ^ 2) 5 1 = q11EdgeS002G030082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge8 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (-13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13872261170649406667769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH6)) = q11EdgeS002G030082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P06AtanDown ^ 2) 5 0 q11EdgeS002G030082P06AtanH6 q11EdgeS002G030082P06AtanH5 q11EdgeS002G030082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1c01c80d8d772b15 : q11EdgeS002G030082P06AtanH4 = N3.frac (1197575787747734205614365) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanH4_exact : hsum (-q11EdgeS002G030082P06AtanDown ^ 2) 4 2 = q11EdgeS002G030082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge8 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (-13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P06AtanH4 = N3.frac (1197575787747734205614365) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1c01c80d8d772b15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-13872261170649406667769 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1261114651877218787979 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH5) = N3.frac (-1261114651877218787979) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1261114651877218787979 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1197575787747734205614365 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH5)) = N3.frac (1197575787747734205614365) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1197575787747734205614365 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1197575787747734205614365 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH5)) = q11EdgeS002G030082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P06AtanDown ^ 2) 4 1 q11EdgeS002G030082P06AtanH5 q11EdgeS002G030082P06AtanH4 q11EdgeS002G030082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_91d9176a0c791896 : q11EdgeS002G030082P06AtanH3 = N3.frac (1448580349698127431454326021593806927937863397221) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanH3_exact : hsum (-q11EdgeS002G030082P06AtanDown ^ 2) 3 3 = q11EdgeS002G030082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge8 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (-13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P06AtanH3 = N3.frac (1448580349698127431454326021593806927937863397221) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91d9176a0c791896
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P06AtanH4 = N3.frac (1197575787747734205614365) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1c01c80d8d772b15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-13872261170649406667769 : Int) * (1197575787747734205614365 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1845898233253640964194115874639441674009877965 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH4) = N3.frac (-1845898233253640964194115874639441674009877965) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1845898233253640964194115874639441674009877965 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1448580349698127431454326021593806927937863397221 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH4)) = N3.frac (1448580349698127431454326021593806927937863397221) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1448580349698127431454326021593806927937863397221 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1448580349698127431454326021593806927937863397221 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH4)) = q11EdgeS002G030082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P06AtanDown ^ 2) 3 2 q11EdgeS002G030082P06AtanH4 q11EdgeS002G030082P06AtanH3 q11EdgeS002G030082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f57b5ebfc9a1c3f6 : q11EdgeS002G030082P06AtanH2 = N3.frac (12267454028760274946448238519309448439901825320761570512911019390923988687) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanH2_exact : hsum (-q11EdgeS002G030082P06AtanDown ^ 2) 2 4 = q11EdgeS002G030082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge8 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (-13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P06AtanH2 = N3.frac (12267454028760274946448238519309448439901825320761570512911019390923988687) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f57b5ebfc9a1c3f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P06AtanH3 = N3.frac (1448580349698127431454326021593806927937863397221) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91d9176a0c791896
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-13872261170649406667769 : Int) * (1448580349698127431454326021593806927937863397221 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-20095084937683072126968797178196234178112391473552438788044803624869949 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH3) = N3.frac (-20095084937683072126968797178196234178112391473552438788044803624869949) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-20095084937683072126968797178196234178112391473552438788044803624869949 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12267454028760274946448238519309448439901825320761570512911019390923988687 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH3)) = N3.frac (12267454028760274946448238519309448439901825320761570512911019390923988687) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12267454028760274946448238519309448439901825320761570512911019390923988687 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12267454028760274946448238519309448439901825320761570512911019390923988687 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH3)) = q11EdgeS002G030082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P06AtanDown ^ 2) 2 3 q11EdgeS002G030082P06AtanH3 q11EdgeS002G030082P06AtanH2 q11EdgeS002G030082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a5bf1613be3bb0a : q11EdgeS002G030082P06AtanH1 = N3.frac (74249014278674159508362866716726100124177763394031934479665869276651772686385868425068100272192251) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanH1_exact : hsum (-q11EdgeS002G030082P06AtanDown ^ 2) 1 5 = q11EdgeS002G030082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge8 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (-13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P06AtanH1 = N3.frac (74249014278674159508362866716726100124177763394031934479665869276651772686385868425068100272192251) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5bf1613be3bb0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P06AtanH2 = N3.frac (12267454028760274946448238519309448439901825320761570512911019390923988687) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f57b5ebfc9a1c3f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-13872261170649406667769 : Int) * (12267454028760274946448238519309448439901825320761570512911019390923988687 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-170177326185897791820964333069407962305631629483637489493528999041972571978850275245190923529303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH2) = N3.frac (-170177326185897791820964333069407962305631629483637489493528999041972571978850275245190923529303) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-170177326185897791820964333069407962305631629483637489493528999041972571978850275245190923529303 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74249014278674159508362866716726100124177763394031934479665869276651772686385868425068100272192251 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH2)) = N3.frac (74249014278674159508362866716726100124177763394031934479665869276651772686385868425068100272192251) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74249014278674159508362866716726100124177763394031934479665869276651772686385868425068100272192251 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74249014278674159508362866716726100124177763394031934479665869276651772686385868425068100272192251 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH2)) = q11EdgeS002G030082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P06AtanDown ^ 2) 1 4 q11EdgeS002G030082P06AtanH2 q11EdgeS002G030082P06AtanH1 q11EdgeS002G030082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5ae4f104ff88d34a : q11EdgeS002G030082P06AtanH0 = N3.frac (90035411827129452335631139295668756406592646502473759764786751285838398396287945661276436045372406186460991951841344515487) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanH0_exact : hsum (-q11EdgeS002G030082P06AtanDown ^ 2) 0 6 = q11EdgeS002G030082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge8 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (-13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P06AtanH0 = N3.frac (90035411827129452335631139295668756406592646502473759764786751285838398396287945661276436045372406186460991951841344515487) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ae4f104ff88d34a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P06AtanH1 = N3.frac (74249014278674159508362866716726100124177763394031934479665869276651772686385868425068100272192251) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5bf1613be3bb0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-13872261170649406667769 : Int) * (74249014278674159508362866716726100124177763394031934479665869276651772686385868425068100272192251 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-343333905912348302326031724436659194947056246549063184286326193084268374301496150761151319432417913795619067204817752673 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH1) = N3.frac (-343333905912348302326031724436659194947056246549063184286326193084268374301496150761151319432417913795619067204817752673) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-343333905912348302326031724436659194947056246549063184286326193084268374301496150761151319432417913795619067204817752673 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90035411827129452335631139295668756406592646502473759764786751285838398396287945661276436045372406186460991951841344515487 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH1)) = N3.frac (90035411827129452335631139295668756406592646502473759764786751285838398396287945661276436045372406186460991951841344515487) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90035411827129452335631139295668756406592646502473759764786751285838398396287945661276436045372406186460991951841344515487 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90035411827129452335631139295668756406592646502473759764786751285838398396287945661276436045372406186460991951841344515487 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P06AtanDown ^ 2)) * q11EdgeS002G030082P06AtanH1)) = q11EdgeS002G030082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P06AtanDown ^ 2) 0 5 q11EdgeS002G030082P06AtanH1 q11EdgeS002G030082P06AtanH0 q11EdgeS002G030082P06AtanH1_exact hBridge33
theorem q11EdgeS002G030082P06AtanP0_exact : (q11EdgeS002G030082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G030082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ace07187a66ee806 : q11EdgeS002G030082P06AtanP1 = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanP1_exact : (q11EdgeS002G030082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G030082P06AtanP1 = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ace07187a66ee806
  have hBridge2 : q11EdgeS002G030082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge10 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13872261170649406667769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P06AtanP0 * (q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13872261170649406667769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13872261170649406667769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P06AtanP0 * (q11EdgeS002G030082P06AtanDown ^ 2)) = q11EdgeS002G030082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06AtanDown ^ 2) 0 q11EdgeS002G030082P06AtanP0 q11EdgeS002G030082P06AtanP1 q11EdgeS002G030082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_488debc383c61cbb : q11EdgeS002G030082P06AtanP2 = N3.frac (192439629986707246702083707479602836343437361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanP2_exact : (q11EdgeS002G030082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G030082P06AtanP2 = N3.frac (192439629986707246702083707479602836343437361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_488debc383c61cbb
  have hBridge2 : q11EdgeS002G030082P06AtanP1 = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ace07187a66ee806
  have hBridge3 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge10 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13872261170649406667769 : Int) * (13872261170649406667769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (192439629986707246702083707479602836343437361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P06AtanP1 * (q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (192439629986707246702083707479602836343437361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192439629986707246702083707479602836343437361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (192439629986707246702083707479602836343437361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P06AtanP1 * (q11EdgeS002G030082P06AtanDown ^ 2)) = q11EdgeS002G030082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06AtanDown ^ 2) 1 q11EdgeS002G030082P06AtanP1 q11EdgeS002G030082P06AtanP2 q11EdgeS002G030082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f2f6750b3b2efdd3 : q11EdgeS002G030082P06AtanP3 = N3.frac (2669572806758738133439293256204257788772165106812925075078389117609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanP3_exact : (q11EdgeS002G030082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G030082P06AtanP3 = N3.frac (2669572806758738133439293256204257788772165106812925075078389117609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2f6750b3b2efdd3
  have hBridge2 : q11EdgeS002G030082P06AtanP2 = N3.frac (192439629986707246702083707479602836343437361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_488debc383c61cbb
  have hBridge3 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge10 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192439629986707246702083707479602836343437361 : Int) * (13872261170649406667769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2669572806758738133439293256204257788772165106812925075078389117609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P06AtanP2 * (q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (2669572806758738133439293256204257788772165106812925075078389117609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2669572806758738133439293256204257788772165106812925075078389117609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2669572806758738133439293256204257788772165106812925075078389117609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P06AtanP2 * (q11EdgeS002G030082P06AtanDown ^ 2)) = q11EdgeS002G030082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06AtanDown ^ 2) 2 q11EdgeS002G030082P06AtanP2 q11EdgeS002G030082P06AtanP3 q11EdgeS002G030082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9e2c03e46c57802f : q11EdgeS002G030082P06AtanP4 = N3.frac (37033011189420794947512115083045269216816168623906238977084147695024414765860812930644321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanP4_exact : (q11EdgeS002G030082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G030082P06AtanP4 = N3.frac (37033011189420794947512115083045269216816168623906238977084147695024414765860812930644321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e2c03e46c57802f
  have hBridge2 : q11EdgeS002G030082P06AtanP3 = N3.frac (2669572806758738133439293256204257788772165106812925075078389117609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2f6750b3b2efdd3
  have hBridge3 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge10 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2669572806758738133439293256204257788772165106812925075078389117609 : Int) * (13872261170649406667769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (37033011189420794947512115083045269216816168623906238977084147695024414765860812930644321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P06AtanP3 * (q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (37033011189420794947512115083045269216816168623906238977084147695024414765860812930644321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37033011189420794947512115083045269216816168623906238977084147695024414765860812930644321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (37033011189420794947512115083045269216816168623906238977084147695024414765860812930644321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P06AtanP3 * (q11EdgeS002G030082P06AtanDown ^ 2)) = q11EdgeS002G030082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06AtanDown ^ 2) 3 q11EdgeS002G030082P06AtanP3 q11EdgeS002G030082P06AtanP4 q11EdgeS002G030082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_abacfb3c2e72adad : q11EdgeS002G030082P06AtanP5 = N3.frac (513731603155227092934878351883119087421472920020658953128037502738629794664964844096608148155462765806753589849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanP5_exact : (q11EdgeS002G030082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G030082P06AtanP5 = N3.frac (513731603155227092934878351883119087421472920020658953128037502738629794664964844096608148155462765806753589849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_abacfb3c2e72adad
  have hBridge2 : q11EdgeS002G030082P06AtanP4 = N3.frac (37033011189420794947512115083045269216816168623906238977084147695024414765860812930644321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e2c03e46c57802f
  have hBridge3 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge10 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37033011189420794947512115083045269216816168623906238977084147695024414765860812930644321 : Int) * (13872261170649406667769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (513731603155227092934878351883119087421472920020658953128037502738629794664964844096608148155462765806753589849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P06AtanP4 * (q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (513731603155227092934878351883119087421472920020658953128037502738629794664964844096608148155462765806753589849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (513731603155227092934878351883119087421472920020658953128037502738629794664964844096608148155462765806753589849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (513731603155227092934878351883119087421472920020658953128037502738629794664964844096608148155462765806753589849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P06AtanP4 * (q11EdgeS002G030082P06AtanDown ^ 2)) = q11EdgeS002G030082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06AtanDown ^ 2) 4 q11EdgeS002G030082P06AtanP4 q11EdgeS002G030082P06AtanP5 q11EdgeS002G030082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dd6e26a27f36179d : q11EdgeS002G030082P06AtanP6 = N3.frac (7126618970585727012385156612379097527936525205333681724739411064935337553395822752882756455536944138090804486737105145109517633876881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanP6_exact : (q11EdgeS002G030082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G030082P06AtanP6 = N3.frac (7126618970585727012385156612379097527936525205333681724739411064935337553395822752882756455536944138090804486737105145109517633876881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dd6e26a27f36179d
  have hBridge2 : q11EdgeS002G030082P06AtanP5 = N3.frac (513731603155227092934878351883119087421472920020658953128037502738629794664964844096608148155462765806753589849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_abacfb3c2e72adad
  have hBridge3 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117780563637 : Int) * (-117780563637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13872261170649406667769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P06AtanDown ^ 2) = (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanDown) := pow_two q11EdgeS002G030082P06AtanDown
  have hBridge10 : (q11EdgeS002G030082P06AtanDown ^ 2) = N3.frac (13872261170649406667769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (513731603155227092934878351883119087421472920020658953128037502738629794664964844096608148155462765806753589849 : Int) * (13872261170649406667769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7126618970585727012385156612379097527936525205333681724739411064935337553395822752882756455536944138090804486737105145109517633876881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P06AtanP5 * (q11EdgeS002G030082P06AtanDown ^ 2)) = N3.frac (7126618970585727012385156612379097527936525205333681724739411064935337553395822752882756455536944138090804486737105145109517633876881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7126618970585727012385156612379097527936525205333681724739411064935337553395822752882756455536944138090804486737105145109517633876881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7126618970585727012385156612379097527936525205333681724739411064935337553395822752882756455536944138090804486737105145109517633876881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P06AtanP5 * (q11EdgeS002G030082P06AtanDown ^ 2)) = q11EdgeS002G030082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P06AtanDown ^ 2) 5 q11EdgeS002G030082P06AtanP5 q11EdgeS002G030082P06AtanP6 q11EdgeS002G030082P06AtanP5_exact hBridge19
def q11EdgeS002G030082P06AtanSeries : QI := ⟨((-166659467216345251064997278940696624382052696928832470945160000318675267561568981314591027037337806144823200311428047687054390340980597483249148190132430897967 : Rat) / (455 * 2 ^ 520)), ((-166659467214866099070660781819809767854709109325031815779790396371580338956387150880948186799079355266395517551846062165446723796110877438044287344843018534097 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G030082P06AtanShifted : QI := ⟨((20593058556138776417245628612948470735699111241322406066906529562506757658251851166979211655610461850927556488862569496772148427217131722092354535837257586162207576196979201 : Rat) / (43392181396484375 * 2 ^ 520)), ((20593058556279839344249487184596714062616793170661117717681217997933482336907123775504703597701868137371595585321285636005006738541522499261749157670036844585509385781831167 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS002G030082P06AtanPositive : QI := ⟨((213360203852412048837295650470609330956872427172085615190276179241183862654857539382157982742701034402897867303545917337835692407516377454345359650194760571005247379189340673 : Rat) / (43392181396484375 * 2 ^ 520)), ((213360203852553111765044205405553946559218109757452605648180153742085384573120260776925345123474504150577850346008776672820377439479788147669351197891728756348181428800775679 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS002G030082P06AtanValue : QI := ⟨((787542536135 : Rat) / 549755813888), ((98442817017 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_ba4452dd04c53240 : q11EdgeS002G030082P06AtanSeries.lo = N3.frac (-166659467216345251064997278940696624382052696928832470945160000318675267561568981314591027037337806144823200311428047687054390340980597483249148190132430897967) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09d6c958ab80b40e : q11EdgeS002G030082P06AtanSeries.hi = N3.frac (-166659467214866099070660781819809767854709109325031815779790396371580338956387150880948186799079355266395517551846062165446723796110877438044287344843018534097) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanSeries_exact : atser q11EdgeS002G030082P06AtanRatio = q11EdgeS002G030082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082P06AtanRatio q11EdgeS002G030082P06AtanDown q11EdgeS002G030082P06AtanUp q11EdgeS002G030082P06AtanH0 q11EdgeS002G030082P06AtanP6 q11EdgeS002G030082P06AtanSeries
    q11EdgeS002G030082P06AtanDown_exact q11EdgeS002G030082P06AtanUp_exact q11EdgeS002G030082P06AtanH0_exact q11EdgeS002G030082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P06AtanDown = N3.frac (-117780563637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082P06AtanUp = N3.frac (-29445140909) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G030082P06AtanH0 = N3.frac (90035411827129452335631139295668756406592646502473759764786751285838398396287945661276436045372406186460991951841344515487) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ae4f104ff88d34a
  have hBridge7 : q11EdgeS002G030082P06AtanP6 = N3.frac (7126618970585727012385156612379097527936525205333681724739411064935337553395822752882756455536944138090804486737105145109517633876881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dd6e26a27f36179d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-117780563637 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117780563636 rfl
  have hBridge11 : q11EdgeS002G030082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-117780563637 : Int) * (90035411827129452335631139295668756406592646502473759764786751285838398396287945661276436045372406186460991951841344515487 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (-10604421552288722903853761684372325322419336647720856139899116111556181059212151128533967322290545306208281350401994317033957535546219 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanH0) = N3.frac (-10604421552288722903853761684372325322419336647720856139899116111556181059212151128533967322290545306208281350401994317033957535546219) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G030082P06AtanDown) = N3.frac (117780563637) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-117780563637) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (117780563637 : Int) * (7126618970585727012385156612379097527936525205333681724739411064935337553395822752882756455536944138090804486737105145109517633876881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (839377199181723651546139825538527638357757292243458192200174122175518463997812587195880021911341610060918113534664735032731661011209649643576197 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G030082P06AtanDown) * q11EdgeS002G030082P06AtanP6) = N3.frac (839377199181723651546139825538527638357757292243458192200174122175518463997812587195880021911341610060918113534664735032731661011209649643576197) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (839377199181723651546139825538527638357757292243458192200174122175518463997812587195880021911341610060918113534664735032731661011209649643576197 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (839377199181723651546139825538527638357757292243458192200174122175518463997812587195880021911341610060918113534664735032731661011209649643576197 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G030082P06AtanDown) * q11EdgeS002G030082P06AtanP6) / (13 : Rat)) = N3.frac (839377199181723651546139825538527638357757292243458192200174122175518463997812587195880021911341610060918113534664735032731661011209649643576197) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-10604421552288722903853761684372325322419336647720856139899116111556181059212151128533967322290545306208281350401994317033957535546219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (839377199181723651546139825538527638357757292243458192200174122175518463997812587195880021911341610060918113534664735032731661011209649643576197 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-166659467216345251064997278940696624382052696928832470945160000318675267561568981314591027037337806144823200311428047687054390340980597483249148190132430897967 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanH0) - (((-q11EdgeS002G030082P06AtanDown) * q11EdgeS002G030082P06AtanP6) / (13 : Rat))) = N3.frac (-166659467216345251064997278940696624382052696928832470945160000318675267561568981314591027037337806144823200311428047687054390340980597483249148190132430897967) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-10604421552288722903853761684372325322419336647720856139899116111556181059212151128533967322290545306208281350401994317033957535546219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (839377199181723651546139825538527638357757292243458192200174122175518463997812587195880021911341610060918113534664735032731661011209649643576197 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-166659467216286494661054558285088394594264999994147427934702958245221255373016695022111180156234094543289406398723783419106963809528306266978363514657380564177 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanH0) + (((-q11EdgeS002G030082P06AtanDown) * q11EdgeS002G030082P06AtanP6) / (13 : Rat))) = N3.frac (-166659467216286494661054558285088394594264999994147427934702958245221255373016695022111180156234094543289406398723783419106963809528306266978363514657380564177) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-29445140909 : Int) * 1099511627776 - (-117780563637 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G030082P06AtanUp - q11EdgeS002G030082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-166659467216286494661054558285088394594264999994147427934702958245221255373016695022111180156234094543289406398723783419106963809528306266978363514657380564177 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-166659467214866099070660781819809767854709109325031815779790396371580338956387150880948186799079355266395517551846062165446723796110877438044287344843018534097 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanH0) + (((-q11EdgeS002G030082P06AtanDown) * q11EdgeS002G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P06AtanUp - q11EdgeS002G030082P06AtanDown)) = N3.frac (-166659467214866099070660781819809767854709109325031815779790396371580338956387150880948186799079355266395517551846062165446723796110877438044287344843018534097) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G030082P06AtanSeries.lo = N3.frac (-166659467216345251064997278940696624382052696928832470945160000318675267561568981314591027037337806144823200311428047687054390340980597483249148190132430897967) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba4452dd04c53240
  have hBridge53 : q11EdgeS002G030082P06AtanSeries.hi = N3.frac (-166659467214866099070660781819809767854709109325031815779790396371580338956387150880948186799079355266395517551846062165446723796110877438044287344843018534097) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09d6c958ab80b40e
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-166659467216345251064997278940696624382052696928832470945160000318675267561568981314591027037337806144823200311428047687054390340980597483249148190132430897967 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-166659467216345251064997278940696624382052696928832470945160000318675267561568981314591027037337806144823200311428047687054390340980597483249148190132430897967 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanH0) - (((-q11EdgeS002G030082P06AtanDown) * q11EdgeS002G030082P06AtanP6) / (13 : Rat))) = q11EdgeS002G030082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-166659467214866099070660781819809767854709109325031815779790396371580338956387150880948186799079355266395517551846062165446723796110877438044287344843018534097 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-166659467214866099070660781819809767854709109325031815779790396371580338956387150880948186799079355266395517551846062165446723796110877438044287344843018534097 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G030082P06AtanDown * q11EdgeS002G030082P06AtanH0) + (((-q11EdgeS002G030082P06AtanDown) * q11EdgeS002G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P06AtanUp - q11EdgeS002G030082P06AtanDown)) = q11EdgeS002G030082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5920f8570534e247 : q11EdgeS002G030082P06AtanShifted.lo = N3.frac (20593058556138776417245628612948470735699111241322406066906529562506757658251851166979211655610461850927556488862569496772148427217131722092354535837257586162207576196979201) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_636eb31070ec0268 : q11EdgeS002G030082P06AtanShifted.hi = N3.frac (20593058556279839344249487184596714062616793170661117717681217997933482336907123775504703597701868137371595585321285636005006738541522499261749157670036844585509385781831167) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanShifted_exact : atanS q11EdgeS002G030082P06AtanReduced = q11EdgeS002G030082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082P06AtanReduced q11EdgeS002G030082P06AtanRatio q11EdgeS002G030082P06AtanIndex q11EdgeS002G030082P06AtanSeries q11EdgeS002G030082P06AtanShifted
    q11EdgeS002G030082P06AtanIndex_exact q11EdgeS002G030082P06AtanRatio_exact q11EdgeS002G030082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G030082P06AtanSeries.lo = N3.frac (-166659467216345251064997278940696624382052696928832470945160000318675267561568981314591027037337806144823200311428047687054390340980597483249148190132430897967) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba4452dd04c53240
  have hBridge9 : q11EdgeS002G030082P06AtanSeries.hi = N3.frac (-166659467214866099070660781819809767854709109325031815779790396371580338956387150880948186799079355266395517551846062165446723796110877438044287344843018534097) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09d6c958ab80b40e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-166659467216345251064997278940696624382052696928832470945160000318675267561568981314591027037337806144823200311428047687054390340980597483249148190132430897967 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (20593058556138776417245628612948470735699111241322406066906529562506757658251851166979211655610461850927556488862569496772148427217131722092354535837257586162207576196979201 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G030082P06AtanSeries.lo) = N3.frac (20593058556138776417245628612948470735699111241322406066906529562506757658251851166979211655610461850927556488862569496772148427217131722092354535837257586162207576196979201) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-166659467214866099070660781819809767854709109325031815779790396371580338956387150880948186799079355266395517551846062165446723796110877438044287344843018534097 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (20593058556279839344249487184596714062616793170661117717681217997933482336907123775504703597701868137371595585321285636005006738541522499261749157670036844585509385781831167 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G030082P06AtanSeries.hi) = N3.frac (20593058556279839344249487184596714062616793170661117717681217997933482336907123775504703597701868137371595585321285636005006738541522499261749157670036844585509385781831167) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G030082P06AtanShifted.lo = N3.frac (20593058556138776417245628612948470735699111241322406066906529562506757658251851166979211655610461850927556488862569496772148427217131722092354535837257586162207576196979201) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5920f8570534e247
  have hBridge21 : q11EdgeS002G030082P06AtanShifted.hi = N3.frac (20593058556279839344249487184596714062616793170661117717681217997933482336907123775504703597701868137371595585321285636005006738541522499261749157670036844585509385781831167) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_636eb31070ec0268
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (20593058556138776417245628612948470735699111241322406066906529562506757658251851166979211655610461850927556488862569496772148427217131722092354535837257586162207576196979201 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (20593058556138776417245628612948470735699111241322406066906529562506757658251851166979211655610461850927556488862569496772148427217131722092354535837257586162207576196979201 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G030082P06AtanSeries.lo) = q11EdgeS002G030082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (20593058556279839344249487184596714062616793170661117717681217997933482336907123775504703597701868137371595585321285636005006738541522499261749157670036844585509385781831167 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (20593058556279839344249487184596714062616793170661117717681217997933482336907123775504703597701868137371595585321285636005006738541522499261749157670036844585509385781831167 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G030082P06AtanSeries.hi) = q11EdgeS002G030082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G030082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_61dc84b07310e5a1 : q11EdgeS002G030082P06AtanPositive.lo = N3.frac (213360203852412048837295650470609330956872427172085615190276179241183862654857539382157982742701034402897867303545917337835692407516377454345359650194760571005247379189340673) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a2ed1a10aba5322 : q11EdgeS002G030082P06AtanPositive.hi = N3.frac (213360203852553111765044205405553946559218109757452605648180153742085384573120260776925345123474504150577850346008776672820377439479788147669351197891728756348181428800775679) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P06AtanPositive_exact : atanP q11EdgeS002G030082P06AtanMagnitude = q11EdgeS002G030082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082P06AtanMagnitude q11EdgeS002G030082P06AtanReduced q11EdgeS002G030082P06AtanShifted q11EdgeS002G030082P06AtanPositive
    q11EdgeS002G030082P06AtanReduced_exact q11EdgeS002G030082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P06AtanMagnitude = N3.frac (436905755134910742081) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (1 : Int) * 60796600287500000000 < (436905755134910742081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376109154847410742080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082P06AtanShifted.lo = N3.frac (20593058556138776417245628612948470735699111241322406066906529562506757658251851166979211655610461850927556488862569496772148427217131722092354535837257586162207576196979201) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5920f8570534e247
  have hBridge24 : q11EdgeS002G030082P06AtanShifted.hi = N3.frac (20593058556279839344249487184596714062616793170661117717681217997933482336907123775504703597701868137371595585321285636005006738541522499261749157670036844585509385781831167) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_636eb31070ec0268
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (20593058556279839344249487184596714062616793170661117717681217997933482336907123775504703597701868137371595585321285636005006738541522499261749157670036844585509385781831167 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (213360203852412048837295650470609330956872427172085615190276179241183862654857539382157982742701034402897867303545917337835692407516377454345359650194760571005247379189340673 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P06AtanShifted.hi) = N3.frac (213360203852412048837295650470609330956872427172085615190276179241183862654857539382157982742701034402897867303545917337835692407516377454345359650194760571005247379189340673) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (20593058556138776417245628612948470735699111241322406066906529562506757658251851166979211655610461850927556488862569496772148427217131722092354535837257586162207576196979201 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (213360203852553111765044205405553946559218109757452605648180153742085384573120260776925345123474504150577850346008776672820377439479788147669351197891728756348181428800775679 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P06AtanShifted.lo) = N3.frac (213360203852553111765044205405553946559218109757452605648180153742085384573120260776925345123474504150577850346008776672820377439479788147669351197891728756348181428800775679) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082P06AtanPositive.lo = N3.frac (213360203852412048837295650470609330956872427172085615190276179241183862654857539382157982742701034402897867303545917337835692407516377454345359650194760571005247379189340673) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61dc84b07310e5a1
  have hBridge46 : q11EdgeS002G030082P06AtanPositive.hi = N3.frac (213360203852553111765044205405553946559218109757452605648180153742085384573120260776925345123474504150577850346008776672820377439479788147669351197891728756348181428800775679) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a2ed1a10aba5322
  have hInt47 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (213360203852412048837295650470609330956872427172085615190276179241183862654857539382157982742701034402897867303545917337835692407516377454345359650194760571005247379189340673 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (213360203852412048837295650470609330956872427172085615190276179241183862654857539382157982742701034402897867303545917337835692407516377454345359650194760571005247379189340673 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P06AtanShifted.hi) = q11EdgeS002G030082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (213360203852553111765044205405553946559218109757452605648180153742085384573120260776925345123474504150577850346008776672820377439479788147669351197891728756348181428800775679 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (213360203852553111765044205405553946559218109757452605648180153742085384573120260776925345123474504150577850346008776672820377439479788147669351197891728756348181428800775679 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P06AtanShifted.lo) = q11EdgeS002G030082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082P06AtanValue_exact : atanI q11EdgeS002G030082P06AtanArgument = q11EdgeS002G030082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082P06AtanArgument q11EdgeS002G030082P06AtanMagnitude q11EdgeS002G030082P06AtanPositive q11EdgeS002G030082P06AtanValue
    q11EdgeS002G030082P06AtanMagnitude_exact q11EdgeS002G030082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P06AtanArgument = N3.frac (436905755134910742081) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (0 : Int) * 60796600287500000000 ≤ (436905755134910742081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436905755134910742081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P06AtanPositive.lo = N3.frac (213360203852412048837295650470609330956872427172085615190276179241183862654857539382157982742701034402897867303545917337835692407516377454345359650194760571005247379189340673) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61dc84b07310e5a1
  have hBridge10 : q11EdgeS002G030082P06AtanPositive.hi = N3.frac (213360203852553111765044205405553946559218109757452605648180153742085384573120260776925345123474504150577850346008776672820377439479788147669351197891728756348181428800775679) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a2ed1a10aba5322
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1575085072270 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (213360203852412048837295650470609330956872427172085615190276179241183862654857539382157982742701034402897867303545917337835692407516377454345359650194760571005247379189340673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10217706702797130322618708776923319576874824555918222851953002642723920753926194298758679210260837955062425216334778317206879777554460639284294941302614530029870678433333248 rfl
  have hInt13 : (213360203852412048837295650470609330956872427172085615190276179241183862654857539382157982742701034402897867303545917337835692407516377454345359650194760571005247379189340673 : Int) * 1099511627776 < ((1575085072270 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138721565956477324762981422428732441848982388539041225069536754605650166982486497948430109990567801195302918911469204913712505395283324744642153064013993469970129321566666751 rfl
  have hBridge14 : (rdn q11EdgeS002G030082P06AtanPositive.lo) = N3.frac (1575085072270) 1099511627776 := root129_rdn_cert (1575085072270 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1575085072272 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (213360203852553111765044205405553946559218109757452605648180153742085384573120260776925345123474504150577850346008776672820377439479788147669351197891728756348181428800775679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16378763351184590589730662912975741433693368169217383516692789219136655797757202173874338196542353355112476520858698611039775294183358017316880382480288198114314428721659903 rfl
  have hInt17 : (213360203852553111765044205405553946559218109757452605648180153742085384573120260776925345123474504150577850346008776672820377439479788147669351197891728756348181428800775679 : Int) * 1099511627776 ≤ (1575085072272 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 132560509308089864495869468292680019992163844925742064404796968029237431938655490073314451004286285795252867606945284619879609878654427366609567622836319801885685571278340096 rfl
  have hBridge18 : (rup q11EdgeS002G030082P06AtanPositive.hi) = N3.frac (1575085072272) 1099511627776 := root129_rup_cert (1575085072272 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082P06AtanValue.lo = N3.frac (787542536135) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G030082P06AtanValue.hi = N3.frac (98442817017) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1575085072270 : Int) * 549755813888 = (787542536135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082P06AtanPositive.lo) = q11EdgeS002G030082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1575085072272 : Int) * 68719476736 = (98442817017 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082P06AtanPositive.hi) = q11EdgeS002G030082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082P06 : EV := ⟨⟨((-176715578919 : Rat) / 274877906944), ((-706862315673 : Rat) / 1099511627776)⟩, ⟨((92774217405 : Rat) / 274877906944), ((371096869621 : Rat) / 1099511627776)⟩, ⟨((787542536135 : Rat) / 549755813888), ((98442817017 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G030082P06AtU_exact : edge q11EdgeS002G030082P06U q11EdgeS002G030082Y = q11EdgeS002G030082P06 := by
  refine q11Edge082_exact q11EdgeS002G030082P06U q11EdgeS002G030082Y q11EdgeS002G030082P06LogArgument q11EdgeS002G030082P06AtanArgument q11EdgeS002G030082P06LogValue q11EdgeS002G030082P06AtanValue q11EdgeS002G030082P06
    q11EdgeS002G030082P06LogArgument_exact q11EdgeS002G030082P06AtanArgument_exact q11EdgeS002G030082P06LogValue_exact q11EdgeS002G030082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P06U = N3.frac (436905755134910742081) (314755472843930845000) := rfl
  have hBridge5 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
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
  have hInt17 : 0 < (314755472843930845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314755472843930844999 rfl
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (436905755134910742081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436905755134910742081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082P06LogValue.lo = N3.frac (92774217405) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G030082P06LogValue.hi = N3.frac (371096869621) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (92774217405 : Int) * (274877906944 : Int) = (92774217405 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.lo) = N3.frac (92774217405) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (371096869621 : Int) * (1099511627776 : Int) = (371096869621 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.hi) = N3.frac (371096869621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082P06AtanValue.lo = N3.frac (787542536135) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G030082P06AtanValue.hi = N3.frac (98442817017) (68719476736) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((92774217405 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-182103689539 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.lo) - (1 : Rat)) = N3.frac (-182103689539) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (436905755134910742081 : Int) * (-182103689539 : Int) * (86519325574508741847081287680000 : Int) = (-79562149990890140836394526790659 : Int) * 314755472843930845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.lo) - (1 : Rat))) = N3.frac (-79562149990890140836394526790659) (86519325574508741847081287680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (787542536135 : Int) * (1081491569681359273088516096 : Int) = (299249429867522625867578125 : Int) * 62951094568786169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082P06AtanValue.lo) = N3.frac (299249429867522625867578125) (1081491569681359273088516096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-79562149990890140836394526790659 : Int) * 1081491569681359273088516096 + (299249429867522625867578125 : Int) * 86519325574508741847081287680000) * (86519325574508741847081287680000 : Int) = (-55622195601488330766988276790659 : Int) * 86519325574508741847081287680000 * 1081491569681359273088516096 := rfl
  have hBridge57 : ((q11EdgeS002G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P06AtanValue.lo)) = N3.frac (-55622195601488330766988276790659) (86519325574508741847081287680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((371096869621 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-728414758155 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.hi) - (1 : Rat)) = N3.frac (-728414758155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69215460459606993477665030144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (436905755134910742081 : Int) * (-728414758155 : Int) * (69215460459606993477665030144000 : Int) = (-63649719992624731518088639284111 : Int) * 314755472843930845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.hi) - (1 : Rat))) = N3.frac (-63649719992624731518088639284111) (69215460459606993477665030144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135186446210169909136064512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (98442817017 : Int) * (135186446210169909136064512 : Int) = (37406178733487825577421875 : Int) * 62951094568786169 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082P06AtanValue.hi) = N3.frac (37406178733487825577421875) (135186446210169909136064512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69215460459606993477665030144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135186446210169909136064512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69215460459606993477665030144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-63649719992624731518088639284111 : Int) * 135186446210169909136064512 + (37406178733487825577421875 : Int) * 69215460459606993477665030144000) * (69215460459606993477665030144000 : Int) = (-44497756481078964822448639284111 : Int) * 69215460459606993477665030144000 * 135186446210169909136064512 := rfl
  have hBridge77 : ((q11EdgeS002G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P06AtanValue.hi)) = N3.frac (-44497756481078964822448639284111) (69215460459606993477665030144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86519325574508741847081287680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-706862315676 : Int) * 86519325574508741847081287680000 ≤ (-55622195601488330766988276790659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55516368252781712086011389935616 rfl
  have hInt80 : (-55622195601488330766988276790659 : Int) * 1099511627776 < ((-706862315676 : Int)+1) * 86519325574508741847081287680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31002957321727029761069897744383 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P06AtanValue.lo))) = N3.frac (-706862315676) 1099511627776 := root129_rdn_cert (-706862315676 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69215460459606993477665030144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-706862315673 : Int)-1) * 69215460459606993477665030144000 < (-44497756481078964822448639284111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28797392863771400649708733988863 rfl
  have hInt84 : (-44497756481078964822448639284111 : Int) * 1099511627776 ≤ (-706862315673 : Int) * 69215460459606993477665030144000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40418067595835592827956296155136 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P06AtanValue.hi))) = N3.frac (-706862315673) 1099511627776 := root129_rup_cert (-706862315673 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082P06.g.lo = N3.frac (-176715578919) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-706862315676 : Int) * 274877906944 = (-176715578919 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P06AtanValue.lo))) = q11EdgeS002G030082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082P06.g.hi = N3.frac (-706862315673) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-706862315673 : Int) * 1099511627776 = (-706862315673 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P06AtanValue.hi))) = q11EdgeS002G030082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082P06.l.lo = N3.frac (92774217405) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (92774217405 : Int) * 274877906944 = (92774217405 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.lo) = q11EdgeS002G030082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082P06.l.hi = N3.frac (371096869621) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (371096869621 : Int) * 1099511627776 = (371096869621 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P06LogValue.hi) = q11EdgeS002G030082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082P06.a.lo = N3.frac (787542536135) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (787542536135 : Int) * 549755813888 = (787542536135 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G030082P06AtanValue.lo = q11EdgeS002G030082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082P06.a.hi = N3.frac (98442817017) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (98442817017 : Int) * 68719476736 = (98442817017 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G030082P06AtanValue.hi = q11EdgeS002G030082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082P06_exact : edge (q11EdgeS002G030082X - pinnedEdge 6) q11EdgeS002G030082Y = q11EdgeS002G030082P06 := by
  rw [q11EdgeS002G030082P06U_exact]
  exact q11EdgeS002G030082P06AtU_exact

end Li2Lean.P0.Q11Data
end
